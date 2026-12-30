module

public import Mathlib
public import Solution.ProbBounds
public import Solution.LogicTower
public import Solution.H1
public import Solution.H1Main
public import Solution.H1UnivGe3

/-!
# `UnivPairs` Probability Bound for `H1` (`q = 2`, `α = 1/2`)

Defines the symmetric first-order relation `relPredH1Two : DefPred (0 + 3)` (`k_r = 0`):
`S_2(v; x, y) :≡ ∃ w₁ w₂ w₃, w₁ ~ x ∧ w₂ ~ y ∧ w₁ ~ w₂ ∧ w₁ ~ w₃ ∧ w₂ ~ w₃ ∧ w₃ ~ v`
and proves that `UnivPairs (evalRel relPredH1Two G) M` fails with exponentially small
probability under `G(n, n^{-1/2})`.
-/

@[expose] public section

open FirstOrder Filter MeasureTheory Finset unitInterval
open scoped Classical

namespace ShelahSpencerZeroOneLaw.H1UnivTwo

open ShelahSpencerZeroOneLaw.H1
open ShelahSpencerZeroOneLaw.LogicTower
open ShelahSpencerZeroOneLaw.H1Main
open ShelahSpencerZeroOneLaw.H1UnivGe3

/-! ## Part 1: The First-Order Formula `relPredH1Two` -/

/-- `relPredH1Two` (`k_r = 0`):
`evalRel relPredH1Two G r v x y ↔ ∃ w₁ w₂ w₃, w₁ ~ x ∧ w₂ ~ y ∧ w₁ ~ w₂ ∧ w₁ ~ w₃ ∧ w₂ ~ w₃ ∧ w₃ ~ v`. -/
def relPredH1Two : DefPred (0 + 3) :=
  let iv : Fin 6 := ⟨0, by omega⟩
  let ix : Fin 6 := ⟨1, by omega⟩
  let iy : Fin 6 := ⟨2, by omega⟩
  let iw1 : Fin 6 := ⟨3, by omega⟩
  let iw2 : Fin 6 := ⟨4, by omega⟩
  let iw3 : Fin 6 := ⟨5, by omega⟩
  let body : DefPred 6 :=
    (DefPred.adj iw1 ix).and
      ((DefPred.adj iw2 iy).and
        ((DefPred.adj iw1 iw2).and
          ((DefPred.adj iw1 iw3).and
            ((DefPred.adj iw2 iw3).and (DefPred.adj iw3 iv)))))
  body.ex.ex.ex.ofEquiv
    (fun _ G xs =>
      ∃ w1 w2 w3,
        G.Adj w1 (xs ⟨1, by omega⟩) ∧
        G.Adj w2 (xs ⟨2, by omega⟩) ∧
        G.Adj w1 w2 ∧
        G.Adj w1 w3 ∧
        G.Adj w2 w3 ∧
        G.Adj w3 (xs ⟨0, by omega⟩))
    (by
      intro n G xs
      dsimp only [body, iv, ix, iy, iw1, iw2, iw3, DefPred.ex, DefPred.and, DefPred.adj]
      constructor
      · rintro ⟨w1, w2, w3, h1, h2, h3, h4, h5, h6⟩
        refine ⟨w1, w2, w3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simpa [Fin.snoc] using ‹_›
      · rintro ⟨w1, w2, w3, h1, h2, h3, h4, h5, h6⟩
        refine ⟨w1, w2, w3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simpa [Fin.snoc] using ‹_›)

lemma evalRel_relPredH1Two {n : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin 0 → Fin n) (v x y : Fin n) :
    evalRel relPredH1Two G r v x y ↔
      ∃ w1 w2 w3 : Fin n,
        G.Adj w1 x ∧ G.Adj w2 y ∧ G.Adj w1 w2 ∧ G.Adj w1 w3 ∧ G.Adj w2 w3 ∧ G.Adj w3 v := by
  simp only [evalRel, relPredH1Two, DefPred.ofEquiv_pred]
  constructor
  · rintro ⟨w1, w2, w3, h1, h2, h3, h4, h5, h6⟩
    exact ⟨w1, w2, w3, by simpa [Fin.snoc] using h1, by simpa [Fin.snoc] using h2,
      h3, h4, h5, by simpa [Fin.snoc] using h6⟩
  · rintro ⟨w1, w2, w3, h1, h2, h3, h4, h5, h6⟩
    exact ⟨w1, w2, w3, by simpa [Fin.snoc] using h1, by simpa [Fin.snoc] using h2,
      h3, h4, h5, by simpa [Fin.snoc] using h6⟩

lemma evalRel_relPredH1Two_symm {n : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin 0 → Fin n) (v x y : Fin n) :
    evalRel relPredH1Two G r v x y ↔ evalRel relPredH1Two G r v y x := by
  rw [evalRel_relPredH1Two, evalRel_relPredH1Two]
  constructor
  · rintro ⟨w1, w2, w3, h1, h2, h3, h4, h5, h6⟩
    exact ⟨w2, w1, w3, h2, h1, h3.symm, h5, h4, h6⟩
  · rintro ⟨w1, w2, w3, h1, h2, h3, h4, h5, h6⟩
    exact ⟨w2, w1, w3, h2, h1, h3.symm, h5, h4, h6⟩

/-! ## Part 2: Dynamic-Cut Conditioning Lemma -/

/-- Conditioning lemma where the cut edge set `Ucut` is allowed to depend on `G ∩ Ubase`,
provided `Ucut Hbase ⊆ allEdges n \ Ubase` for every `Hbase ⊆ Ubase`. -/
lemma binomialRandom_real_cond_dyn_le (n : ℕ) (p : I)
    (Ubase : Finset (Sym2 (Fin n))) (hUbase : Ubase ⊆ allEdges n)
    (Ucut : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)))
    (hUcut : ∀ Hbase ⊆ Ubase, Ucut Hbase ⊆ allEdges n \ Ubase)
    (A : Finset (Sym2 (Fin n)) → Prop)
    (B : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop)
    (c : ℝ) (hc : 0 ≤ c)
    (hcond : ∀ Hbase ⊆ Ubase, ∀ Hout ⊆ allEdges n \ Ucut Hbase,
      Hout ∩ Ubase = Hbase → A Hout →
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | B Hout (edgeFinset n G ∩ Ucut Hbase)} ≤ c) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) |
        let Hbase := edgeFinset n G ∩ Ubase
        let Uout := allEdges n \ Ucut Hbase
        A (edgeFinset n G ∩ Uout) ∧ B (edgeFinset n G ∩ Uout) (edgeFinset n G ∩ Ucut Hbase)} ≤ c := by
  classical
  set E : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) |
      let Hbase := edgeFinset n G ∩ Ubase
      let Uout := allEdges n \ Ucut Hbase
      A (edgeFinset n G ∩ Uout) ∧ B (edgeFinset n G ∩ Uout) (edgeFinset n G ∩ Ucut Hbase)}
  have hsum_eq : (SimpleGraph.binomialRandom (Fin n) p).real E =
      ∑ Hbase ∈ Ubase.powerset,
        (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Ubase = Hbase ∧ G ∈ E} := by
    have hdisj : (Ubase.powerset : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint
        (fun Hbase => {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Ubase = Hbase ∧ G ∈ E}) := by
      intro H1 _ H2 _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro G h1 h2
      exact hne (h1.1.symm.trans h2.1)
    have hunion : E = ⋃ Hbase ∈ Ubase.powerset,
        {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Ubase = Hbase ∧ G ∈ E} := by
      ext G; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_powerset]
      constructor
      · intro hG
        exact ⟨edgeFinset n G ∩ Ubase, Finset.inter_subset_right, rfl, hG⟩
      · rintro ⟨_, _, _, hG⟩; exact hG
    conv_lhs => rw [hunion]
    rw [measureReal_def,
      measure_biUnion_finset hdisj (fun _ _ => Prob.measurableSet_of_fin n _),
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    rfl
  rw [hsum_eq]
  have hterm : ∀ Hbase ∈ Ubase.powerset,
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Ubase = Hbase ∧ G ∈ E} ≤
      c * (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Ubase = Hbase} := by
    intro Hbase hHb_mem
    have hHb : Hbase ⊆ Ubase := Finset.mem_powerset.mp hHb_mem
    have hUc_sub : Ucut Hbase ⊆ allEdges n := (hUcut Hbase hHb).trans Finset.sdiff_subset
    have hdisj_bc : Disjoint Ubase (Ucut Hbase) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.mem_sdiff.mp (hUcut Hbase hHb he2)).2 he1
    set Uout := allEdges n \ Ucut Hbase
    have hUout_sub : Uout ⊆ allEdges n := Finset.sdiff_subset
    have hdisj_oc : Disjoint Uout (Ucut Hbase) := Finset.sdiff_disjoint
    have hUbase_sub_out : Ubase ⊆ Uout := by
      intro e he
      exact Finset.mem_sdiff.mpr ⟨hUbase he, Finset.disjoint_left.mp hdisj_bc he⟩
    let Sgood := Uout.powerset.filter (fun T => T ∩ Ubase = Hbase ∧ A T)
    let Sall := Uout.powerset.filter (fun T => T ∩ Ubase = Hbase)
    have hdecomp : {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Ubase = Hbase ∧ G ∈ E} =
        ⋃ T ∈ Sgood, {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Uout = T ∧ B T (edgeFinset n G ∩ Ucut Hbase)} := by
      ext G
      have hinter : edgeFinset n G ∩ Uout ∩ Ubase = edgeFinset n G ∩ Ubase := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hUbase_sub_out]
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Sgood, Finset.mem_filter, Finset.mem_powerset, E]
      constructor
      · rintro ⟨h1, h2⟩
        rw [h1] at h2
        refine ⟨edgeFinset n G ∩ Uout, ⟨Finset.inter_subset_right, ?_, h2.1⟩, rfl, h2.2⟩
        rw [hinter]; exact h1
      · rintro ⟨T, ⟨_, hTb, hAT⟩, rfl, hBT⟩
        have h1 : edgeFinset n G ∩ Ubase = Hbase := by rw [← hinter]; exact hTb
        refine ⟨h1, ?_⟩
        rw [h1]
        exact ⟨hAT, hBT⟩
    have hdisj_S : (Sgood : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint
        (fun T => {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Uout = T ∧ B T (edgeFinset n G ∩ Ucut Hbase)}) := by
      intro T1 _ T2 _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro G h1 h2
      exact hne (h1.1.symm.trans h2.1)
    rw [hdecomp, measureReal_def,
      measure_biUnion_finset hdisj_S (fun _ _ => Prob.measurableSet_of_fin n _),
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    have hstep : ∑ T ∈ Sgood,
        (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Uout = T ∧ B T (edgeFinset n G ∩ Ucut Hbase)} ≤
        ∑ T ∈ Sall, c * (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Uout = T} := by
      have hsub_S : Sgood ⊆ Sall := fun T hT => by
        have ⟨h1, h2, _⟩ := Finset.mem_filter.mp hT
        exact Finset.mem_filter.mpr ⟨h1, h2⟩
      calc ∑ T ∈ Sgood,
            (SimpleGraph.binomialRandom (Fin n) p).real
              {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Uout = T ∧ B T (edgeFinset n G ∩ Ucut Hbase)}
        _ = ∑ T ∈ Sgood,
              (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Uout = T} *
              (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | B T (edgeFinset n G ∩ Ucut Hbase)} := by
            refine Finset.sum_congr rfl fun T _ => ?_
            exact binomialRandom_real_indep_two n p Uout (Ucut Hbase) hUout_sub hUc_sub hdisj_oc
              (fun H => H = T) (fun H => B T H)
        _ ≤ ∑ T ∈ Sgood,
              c * (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Uout = T} := by
            refine Finset.sum_le_sum fun T hT => ?_
            have ⟨hTp, hTb, hAT⟩ := Finset.mem_filter.mp hT
            rw [mul_comm c]
            exact mul_le_mul_of_nonneg_left
              (hcond Hbase hHb T (Finset.mem_powerset.mp hTp) hTb hAT) measureReal_nonneg
        _ ≤ ∑ T ∈ Sall,
              c * (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Uout = T} :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_S (fun _ _ _ => mul_nonneg hc measureReal_nonneg)
    have hR : (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Ubase = Hbase} =
        ∑ T ∈ Sall, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Uout = T} := by
      have hdisj_A : (Sall : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint
          (fun T => {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Uout = T}) := by
        intro T1 _ T2 _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro G h1 h2
        exact hne (h1.symm.trans h2)
      have hunion_A : {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Ubase = Hbase} =
          ⋃ T ∈ Sall, {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Uout = T} := by
        ext G
        have hinter : edgeFinset n G ∩ Uout ∩ Ubase = edgeFinset n G ∩ Ubase := by
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hUbase_sub_out]
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Sall, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · intro h1
          exact ⟨edgeFinset n G ∩ Uout, ⟨Finset.inter_subset_right, by rw [hinter]; exact h1⟩, rfl⟩
        · rintro ⟨T, ⟨_, hTb⟩, rfl⟩
          rw [← hinter]; exact hTb
      rw [hunion_A, measureReal_def,
        measure_biUnion_finset hdisj_A (fun _ _ => Prob.measurableSet_of_fin n _),
        ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      rfl
    rw [hR, Finset.mul_sum]
    exact hstep
  calc ∑ Hbase ∈ Ubase.powerset,
        (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Ubase = Hbase ∧ G ∈ E}
    _ ≤ ∑ Hbase ∈ Ubase.powerset,
        c * (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Ubase = Hbase} := Finset.sum_le_sum hterm
    _ = c * ∑ Hbase ∈ Ubase.powerset,
        (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Ubase = Hbase} := (Finset.mul_sum _ _ _).symm
    _ = c * (SimpleGraph.binomialRandom (Fin n) p).real Set.univ := by
        congr 1
        have hdisj : (Ubase.powerset : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint
            (fun Hbase => {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Ubase = Hbase}) := by
          intro H1 _ H2 _ hne
          rw [Function.onFun, Set.disjoint_left]
          intro G h1 h2
          exact hne (h1.symm.trans h2)
        have hunion : (Set.univ : Set (SimpleGraph (Fin n))) = ⋃ Hbase ∈ Ubase.powerset,
            {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Ubase = Hbase} := by
          ext G; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_powerset, true_iff]
          exact ⟨edgeFinset n G ∩ Ubase, Finset.inter_subset_right, rfl⟩
        rw [hunion, measureReal_def,
          measure_biUnion_finset hdisj (fun _ _ => Prob.measurableSet_of_fin n _),
          ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
        rfl
    _ = c := by
        rw [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]

/-! ## Part 3: Vertex Partition and Global Good Events for `q = 2` -/

noncomputable def mV2 (n : ℕ) : ℕ := Nat.floor ((1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2))

noncomputable def Vset2 (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => v.val < mV2 n

noncomputable def Wset2 (n : ℕ) : Finset (Fin n) :=
  Finset.univ \ Vset2 n

lemma card_Vset2_le (n : ℕ) : ((Vset2 n).card : ℝ) ≤ (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
  have h1 : (Vset2 n).card ≤ mV2 n := by
    have hsub : (Vset2 n).image Fin.val ⊆ Finset.range (mV2 n) := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
    calc (Vset2 n).card = ((Vset2 n).image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range (mV2 n)).card := Finset.card_le_card hsub
      _ = mV2 n := Finset.card_range _
  have h2 : (mV2 n : ℝ) ≤ (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2) :=
    Nat.floor_le (by positivity)
  exact (Nat.cast_le.mpr h1).trans h2

lemma card_Vset2_eq {n : ℕ} (hn : 1 ≤ n) : (Vset2 n).card = mV2 n := by
  have hm_le : mV2 n ≤ n := by
    have hsq : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    have hfl : (mV2 n : ℝ) ≤ (n : ℝ) := by
      dsimp only [mV2]
      have := Nat.floor_le (a := (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2)) (by positivity)
      linarith
    exact_mod_cast hfl
  have himg : (Vset2 n).image Fin.val = Finset.range (mV2 n) := by
    ext k; simp only [Finset.mem_image, Vset2, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hk; exact ⟨⟨k, lt_of_lt_of_le hk hm_le⟩, hk, rfl⟩
  calc (Vset2 n).card = ((Vset2 n).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ = (Finset.range (mV2 n)).card := by rw [himg]
    _ = mV2 n := Finset.card_range _

/-- Global event 1: at most `mV2 n / 4` edges inside `Vset2 n`. -/
def GoodIsoV2 (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ((allEdges n).filter (fun e => e ∈ edgeFinset n G ∧ ∀ z ∈ e, z ∈ Vset2 n)).card ≤ mV2 n / 4

/-- Global event 2: every vertex has degree `≤ 2 * n^{1/2}`. -/
def GoodDegAll2 (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ z : Fin n, ((Finset.univ.filter (fun w => G.Adj z w)).card : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2)

/-- Global event 3: every vertex has `≤ 4 * log n + 4` neighbors in `Vset2 n`. -/
def GoodDegV2 (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ z : Fin n, (((Vset2 n).filter (fun w => G.Adj z w)).card : ℝ) ≤ 4 * Real.log (n : ℝ) + 4

/-- Global event 4: every pair of distinct vertices has `≤ 20 * log n + 4` common neighbors. -/
def GoodCommon2 (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v : Fin n, u ≠ v →
    ((Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card : ℝ) ≤ 20 * Real.log (n : ℝ) + 4

lemma prob_not_GoodIsoV2_le {n : ℕ} (hn : 16 ≤ n) (hα : (0 : ℝ) < (1 : ℝ) / 2) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / 2) hα).real
      {G : SimpleGraph (Fin n) | ¬ GoodIsoV2 n G} ≤
      Real.exp (-(1 : ℝ) / 32 * (mV2 n : ℝ)) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / 2) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  set U : Finset (Sym2 (Fin n)) := (allEdges n).filter (fun e => ∀ z ∈ e, z ∈ Vset2 n)
  have hU_sub : U ⊆ allEdges n := Finset.filter_subset _ _
  have hp_eq : (p : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / 2)) := rfl
  have hU_card : (U.card : ℝ) ≤ (1 : ℝ) / 2 * ((mV2 n : ℝ)) ^ 2 := by
    have hcard_prod : 2 * U.card ≤ ((Vset2 n).offDiag).card := by
      have hsub : U.biUnion (fun e => (Vset2 n).offDiag.filter (fun xy => s(xy.1, xy.2) = e)) ⊆ (Vset2 n).offDiag := by
        intro xy hxy
        exact (Finset.mem_filter.mp (Finset.mem_biUnion.mp hxy).choose_spec.2).1
      have hdisj : (U : Set (Sym2 (Fin n))).PairwiseDisjoint
          (fun e => (Vset2 n).offDiag.filter (fun xy => s(xy.1, xy.2) = e)) := by
        intro e1 _ e2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro xy h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hge2 : ∀ e ∈ U, 2 ≤ ((Vset2 n).offDiag.filter (fun xy => s(xy.1, xy.2) = e)).card := by
        intro e he
        have he_all := (Finset.mem_filter.mp he).1
        have he_V := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by
            rw [mem_allEdges, Sym2.mk_isDiag_iff] at he_all; exact he_all
          have haV : a ∈ Vset2 n := he_V a (Sym2.mem_mk_left a b)
          have hbV : b ∈ Vset2 n := he_V b (Sym2.mem_mk_right a b)
          have hsub2 : ({(a, b), (b, a)} : Finset (Fin n × Fin n)) ⊆
              (Vset2 n).offDiag.filter (fun xy => s(xy.1, xy.2) = s(a, b)) := by
            intro xy hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
            rcases hxy with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨haV, hbV, hab⟩, rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hbV, haV, hab.symm⟩, Sym2.eq_swap⟩
          have hne_pair : (a, b) ≠ (b, a) := fun h => hab (congrArg Prod.fst h)
          calc 2 = ({(a, b), (b, a)} : Finset (Fin n × Fin n)).card := (Finset.card_pair hne_pair).symm
            _ ≤ _ := Finset.card_le_card hsub2
      calc 2 * U.card = ∑ _e ∈ U, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ U, ((Vset2 n).offDiag.filter (fun xy => s(xy.1, xy.2) = e)).card := Finset.sum_le_sum hge2
        _ = (U.biUnion (fun e => (Vset2 n).offDiag.filter (fun xy => s(xy.1, xy.2) = e))).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ ((Vset2 n).offDiag).card := Finset.card_le_card hsub
    have hoff : ((Vset2 n).offDiag).card ≤ (mV2 n) * (mV2 n) := by
      rw [Finset.offDiag_card, card_Vset2_eq (by omega)]
      exact Nat.sub_le _ _
    have h2 : (2 : ℝ) * (U.card : ℝ) ≤ (mV2 n : ℝ) ^ 2 := by
      have : 2 * U.card ≤ mV2 n * mV2 n := hcard_prod.trans hoff
      have : ((2 * U.card : ℕ) : ℝ) ≤ ((mV2 n * mV2 n : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith [sq (mV2 n : ℝ)]
    linarith
  have hμ_le : (U.card : ℝ) * (p : ℝ) ≤ (1 : ℝ) / 8 * (mV2 n : ℝ) := by
    have hm_le : (mV2 n : ℝ) ≤ (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2) := Nat.floor_le (by positivity)
    have hmul_pow : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-((1 : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]; norm_num
    calc (U.card : ℝ) * (p : ℝ)
      _ ≤ ((1 : ℝ) / 2 * (mV2 n : ℝ) ^ 2) * (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
          rw [hp_eq]; exact mul_le_mul_of_nonneg_right hU_card (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = (1 : ℝ) / 2 * (mV2 n : ℝ) * ((mV2 n : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by ring
      _ ≤ (1 : ℝ) / 2 * (mV2 n : ℝ) * (((1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hm_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = (1 : ℝ) / 8 * (mV2 n : ℝ) := by rw [mul_assoc ((1 : ℝ) / 4), hmul_pow]; ring
  set a : ℝ := (1 : ℝ) / 4 * (mV2 n : ℝ)
  have hsub : {G : SimpleGraph (Fin n) | ¬ GoodIsoV2 n G} ⊆
      {G : SimpleGraph (Fin n) | a ≤ ((U.filter (fun e => edgeFinset n G ∩ {e} = {e})).card : ℝ)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, GoodIsoV2, not_le] at hG ⊢
    have hfilt_eq : U.filter (fun e => edgeFinset n G ∩ {e} = {e}) =
        (allEdges n).filter (fun e => e ∈ edgeFinset n G ∧ ∀ z ∈ e, z ∈ Vset2 n) := by
      ext e; simp only [U, Finset.mem_filter, Finset.inter_eq_right, Finset.singleton_subset_iff]
      tauto
    rw [hfilt_eq]
    have hgt : mV2 n / 4 + 1 ≤ ((allEdges n).filter (fun e => e ∈ edgeFinset n G ∧ ∀ z ∈ e, z ∈ Vset2 n)).card := hG
    have hdiv : (mV2 n : ℝ) < 4 * ((mV2 n / 4 + 1 : ℕ) : ℝ) := by
      have : mV2 n < 4 * (mV2 n / 4 + 1) := by omega
      exact_mod_cast this
    have hcast : ((mV2 n / 4 + 1 : ℕ) : ℝ) ≤
        (((allEdges n).filter (fun e => e ∈ edgeFinset n G ∧ ∀ z ∈ e, z ∈ Vset2 n)).card : ℝ) := by
      exact_mod_cast hgt
    dsimp only [a]; linarith
  have hmono := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub)
  rw [← measureReal_def, ← measureReal_def] at hmono
  refine hmono.trans ?_
  have hch := binomialRandom_real_chernoff_upper n p U (fun e => {e})
    (fun e he => Finset.singleton_subset_iff.mpr (hU_sub he))
    (fun e1 _ e2 _ hne => Finset.disjoint_singleton.mpr hne)
    (fun e H => H = {e}) 1 a (by norm_num)
  refine hch.trans ?_
  have hsum_eq : ∑ e ∈ U, (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {e} = {e}} = (U.card : ℝ) * (p : ℝ) := by
    have hterm : ∀ e ∈ U, (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {e} = {e}} = (p : ℝ) := by
      intro e he
      have hall := binomialRandom_real_all_edges n p {e} (Finset.singleton_subset_iff.mpr (hU_sub he))
      have heq_set : {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {e} = {e}} =
          {G : SimpleGraph (Fin n) | {e} ⊆ edgeFinset n G} := by
        ext G; simp
      rw [heq_set, hall]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq]
  apply Real.exp_le_exp.mpr
  have he_le : Real.exp 1 ≤ 2.75 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
  have hnn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hμ_nn : 0 ≤ (U.card : ℝ) * (p : ℝ) := mul_nonneg (Nat.cast_nonneg _) p.2.1
  have h1 : (Real.exp 1 - 1) * ((U.card : ℝ) * (p : ℝ)) ≤ 1.75 * ((1 : ℝ) / 8 * (mV2 n : ℝ)) := by
    nlinarith
  dsimp only [a]; linarith

lemma prob_not_GoodDegAll2_le {n : ℕ} (_hn : 2 ≤ n) (hα : (0 : ℝ) < (1 : ℝ) / 2) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / 2) hα).real
      {G : SimpleGraph (Fin n) | ¬ GoodDegAll2 n G} ≤
      (n : ℝ) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / 2) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  have hp_eq : (p : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / 2)) := rfl
  set a : ℝ := 2 * (n : ℝ) ^ ((1 : ℝ) / 2)
  have hsub : {G : SimpleGraph (Fin n) | ¬ GoodDegAll2 n G} ⊆
      ⋃ z ∈ (Finset.univ : Finset (Fin n)),
        {G : SimpleGraph (Fin n) | a ≤ ((Finset.univ.filter (fun w => G.Adj z w)).card : ℝ)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, GoodDegAll2, not_forall, not_le] at hG
    obtain ⟨z, hz⟩ := hG
    exact Set.mem_biUnion (Finset.mem_univ z) (le_of_lt hz)
  have hmono := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub)
  rw [← measureReal_def, ← measureReal_def] at hmono
  refine hmono.trans ((measureReal_biUnion_finset_le p Finset.univ _).trans ?_)
  have hterm : ∀ z ∈ (Finset.univ : Finset (Fin n)),
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | a ≤ ((Finset.univ.filter (fun w => G.Adj z w)).card : ℝ)} ≤
      Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
    intro z _
    set S := (Finset.univ : Finset (Fin n)).erase z
    have hset_eq : {G : SimpleGraph (Fin n) | a ≤ ((Finset.univ.filter (fun w => G.Adj z w)).card : ℝ)} =
        {G : SimpleGraph (Fin n) | a ≤ ((S.filter (fun w => edgeFinset n G ∩ {s(z, w)} = {s(z, w)})).card : ℝ)} := by
      ext G
      have hf : Finset.univ.filter (fun w => G.Adj z w) =
          S.filter (fun w => edgeFinset n G ∩ {s(z, w)} = {s(z, w)}) := by
        ext w; simp only [S, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true,
          Finset.inter_eq_right, Finset.singleton_subset_iff, mem_edgeFinset]
        exact ⟨fun h => ⟨(G.ne_of_adj h).symm, h⟩, fun h => h.2⟩
      simp only [Set.mem_ofPred_eq, hf]
    rw [hset_eq]
    have hU : ∀ w ∈ S, ({s(z, w)} : Finset (Sym2 (Fin n))) ⊆ allEdges n := fun w hw =>
      Finset.singleton_subset_iff.mpr (by
        rw [mem_allEdges, Sym2.mk_isDiag_iff]; exact (Finset.mem_erase.mp hw).1.symm)
    have hch := binomialRandom_real_chernoff_upper n p S (fun w => {s(z, w)}) hU
      (fun w1 _ w2 _ hne => Finset.disjoint_singleton.mpr fun h => by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl)
      (fun w H => H = {s(z, w)}) 1 a (by norm_num)
    refine hch.trans ?_
    have hsum_eq : ∑ w ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {s(z, w)} = {s(z, w)}} = (S.card : ℝ) * (p : ℝ) := by
      have ht : ∀ w ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {s(z, w)} = {s(z, w)}} = (p : ℝ) := by
        intro w hw
        have hall := binomialRandom_real_all_edges n p {s(z, w)} (hU w hw)
        have heq_s : {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {s(z, w)} = {s(z, w)}} =
            {G : SimpleGraph (Fin n) | {s(z, w)} ⊆ edgeFinset n G} := by
          ext G; simp
        rw [heq_s, hall]; simp
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have hS_le : (S.card : ℝ) ≤ (n : ℝ) := by
      have : S.card ≤ n := (Finset.card_le_univ _).trans (by simp)
      exact_mod_cast this
    have hmul : (n : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2)) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num : (1 : ℝ) + -((1 : ℝ) / 2) ≠ 0)]
      norm_num
    have hμ_le : (S.card : ℝ) * (p : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [hp_eq]
      calc (S.card : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2))
        _ ≤ (n : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hS_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ = (n : ℝ) ^ ((1 : ℝ) / 2) := hmul
    apply Real.exp_le_exp.mpr
    have he_le : Real.exp 1 ≤ 2.75 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    have hnn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hμ_nn : 0 ≤ (S.card : ℝ) * (p : ℝ) := mul_nonneg (Nat.cast_nonneg _) p.2.1
    have h1 : (Real.exp 1 - 1) * ((S.card : ℝ) * (p : ℝ)) ≤ 1.75 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      nlinarith
    dsimp only [a]; linarith
  calc ∑ z ∈ Finset.univ, _
    _ ≤ ∑ _z ∈ (Finset.univ : Finset (Fin n)), Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
        Finset.sum_le_sum hterm
    _ = (n : ℝ) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

lemma prob_not_GoodDegV2_le {n : ℕ} (hn : 2 ≤ n) (hα : (0 : ℝ) < (1 : ℝ) / 2) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / 2) hα).real
      {G : SimpleGraph (Fin n) | ¬ GoodDegV2 n G} ≤
      (n : ℝ) ^ (-(3 : ℝ)) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / 2) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  have hp_eq : (p : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / 2)) := rfl
  set a : ℝ := 4 * Real.log (n : ℝ) + 4
  have hsub : {G : SimpleGraph (Fin n) | ¬ GoodDegV2 n G} ⊆
      ⋃ z ∈ (Finset.univ : Finset (Fin n)),
        {G : SimpleGraph (Fin n) | a ≤ (((Vset2 n).filter (fun w => G.Adj z w)).card : ℝ)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, GoodDegV2, not_forall, not_le] at hG
    obtain ⟨z, hz⟩ := hG
    exact Set.mem_biUnion (Finset.mem_univ z) (le_of_lt hz)
  have hmono := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub)
  rw [← measureReal_def, ← measureReal_def] at hmono
  refine hmono.trans ((measureReal_biUnion_finset_le p Finset.univ _).trans ?_)
  have hterm : ∀ z ∈ (Finset.univ : Finset (Fin n)),
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | a ≤ (((Vset2 n).filter (fun w => G.Adj z w)).card : ℝ)} ≤
      (n : ℝ) ^ (-(4 : ℝ)) := by
    intro z _
    set S := (Vset2 n).erase z
    have hset_eq : {G : SimpleGraph (Fin n) | a ≤ (((Vset2 n).filter (fun w => G.Adj z w)).card : ℝ)} =
        {G : SimpleGraph (Fin n) | a ≤ ((S.filter (fun w => edgeFinset n G ∩ {s(z, w)} = {s(z, w)})).card : ℝ)} := by
      ext G
      have hf : (Vset2 n).filter (fun w => G.Adj z w) =
          S.filter (fun w => edgeFinset n G ∩ {s(z, w)} = {s(z, w)}) := by
        ext w; simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.inter_eq_right,
          Finset.singleton_subset_iff, mem_edgeFinset]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨(G.ne_of_adj h2).symm, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩
      simp only [Set.mem_ofPred_eq, hf]
    rw [hset_eq]
    have hU : ∀ w ∈ S, ({s(z, w)} : Finset (Sym2 (Fin n))) ⊆ allEdges n := fun w hw =>
      Finset.singleton_subset_iff.mpr (by
        rw [mem_allEdges, Sym2.mk_isDiag_iff]; exact (Finset.mem_erase.mp hw).1.symm)
    have hch := binomialRandom_real_chernoff_upper n p S (fun w => {s(z, w)}) hU
      (fun w1 _ w2 _ hne => Finset.disjoint_singleton.mpr fun h => by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl)
      (fun w H => H = {s(z, w)}) 1 a (by norm_num)
    refine hch.trans ?_
    have hsum_eq : ∑ w ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {s(z, w)} = {s(z, w)}} = (S.card : ℝ) * (p : ℝ) := by
      have ht : ∀ w ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {s(z, w)} = {s(z, w)}} = (p : ℝ) := by
        intro w hw
        have hall := binomialRandom_real_all_edges n p {s(z, w)} (hU w hw)
        have heq_s : {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {s(z, w)} = {s(z, w)}} =
            {G : SimpleGraph (Fin n) | {s(z, w)} ⊆ edgeFinset n G} := by
          ext G; simp
        rw [heq_s, hall]; simp
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have hS_le : (S.card : ℝ) ≤ (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2) :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset z (Vset2 n)))).trans (card_Vset2_le n)
    have hmul : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-((1 : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]; norm_num
    have hμ_le : (S.card : ℝ) * (p : ℝ) ≤ 1 := by
      rw [hp_eq]
      calc (S.card : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2))
        _ ≤ ((1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ (-((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hS_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ = (1 : ℝ) / 4 := by rw [mul_assoc, hmul, mul_one]
        _ ≤ 1 := by norm_num
    have hrpow : (n : ℝ) ^ (-(4 : ℝ)) = Real.exp (-4 * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < n))]; ring_nf
    rw [hrpow]
    apply Real.exp_le_exp.mpr
    have he_le : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    have hnn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hμ_nn : 0 ≤ (S.card : ℝ) * (p : ℝ) := mul_nonneg (Nat.cast_nonneg _) p.2.1
    have h1 : (Real.exp 1 - 1) * ((S.card : ℝ) * (p : ℝ)) ≤ 2 := by nlinarith
    dsimp only [a]; linarith
  calc ∑ z ∈ Finset.univ, _
    _ ≤ ∑ _z ∈ (Finset.univ : Finset (Fin n)), (n : ℝ) ^ (-(4 : ℝ)) := Finset.sum_le_sum hterm
    _ = (n : ℝ) * (n : ℝ) ^ (-(4 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    _ = (n : ℝ) ^ (-(3 : ℝ)) := by
        rw [← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num : (1 : ℝ) + -(4 : ℝ) ≠ 0)]
        norm_num

lemma prob_not_GoodCommon2_le {n : ℕ} (hn : 2 ≤ n) (hα : (0 : ℝ) < (1 : ℝ) / 2) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / 2) hα).real
      {G : SimpleGraph (Fin n) | ¬ GoodCommon2 n G} ≤
      (n : ℝ) ^ (-(18 : ℝ)) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / 2) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  have hp_eq : (p : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / 2)) := rfl
  set a : ℝ := 20 * Real.log (n : ℝ) + 4
  have hsub : {G : SimpleGraph (Fin n) | ¬ GoodCommon2 n G} ⊆
      ⋃ uv ∈ (Finset.univ : Finset (Fin n × Fin n)),
        {G : SimpleGraph (Fin n) | uv.1 ≠ uv.2 ∧
          a ≤ ((Finset.univ.filter (fun w => G.Adj uv.1 w ∧ G.Adj uv.2 w)).card : ℝ)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, GoodCommon2, not_forall, not_le] at hG
    obtain ⟨u, v, huv, hgt⟩ := hG
    exact Set.mem_biUnion (Finset.mem_univ (u, v)) ⟨huv, le_of_lt hgt⟩
  have hmono := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub)
  rw [← measureReal_def, ← measureReal_def] at hmono
  refine hmono.trans ((measureReal_biUnion_finset_le p Finset.univ _).trans ?_)
  have hterm : ∀ uv ∈ (Finset.univ : Finset (Fin n × Fin n)),
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | uv.1 ≠ uv.2 ∧
          a ≤ ((Finset.univ.filter (fun w => G.Adj uv.1 w ∧ G.Adj uv.2 w)).card : ℝ)} ≤
      (n : ℝ) ^ (-(20 : ℝ)) := by
    intro ⟨u, v⟩ _
    by_cases huv : u ≠ v
    · set S := ((Finset.univ : Finset (Fin n)).erase u).erase v
      have hset_eq : {G : SimpleGraph (Fin n) | u ≠ v ∧
            a ≤ ((Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card : ℝ)} =
          {G : SimpleGraph (Fin n) | a ≤ ((S.filter (fun w => edgeFinset n G ∩ {s(u, w), s(v, w)} = {s(u, w), s(v, w)})).card : ℝ)} := by
        ext G
        have hf : Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w) =
            S.filter (fun w => edgeFinset n G ∩ {s(u, w), s(v, w)} = {s(u, w), s(v, w)}) := by
          ext w
          simp only [S, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true,
            Finset.inter_eq_right, Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_edgeFinset]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨(G.ne_of_adj h2).symm, (G.ne_of_adj h1).symm⟩, h1, h2⟩,
            fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
        simp only [Set.mem_ofPred_eq, hf]
        exact ⟨fun h => h.2, fun h => ⟨huv, h⟩⟩
      rw [hset_eq]
      have hU : ∀ w ∈ S, ({s(u, w), s(v, w)} : Finset (Sym2 (Fin n))) ⊆ allEdges n := fun w hw => by
        have ⟨hwv, hwu⟩ := Finset.mem_erase.mp hw
        have hwu' := (Finset.mem_erase.mp hwu).1
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_allEdges, mem_allEdges,
          Sym2.mk_isDiag_iff, Sym2.mk_isDiag_iff]
        exact ⟨hwu'.symm, hwv.symm⟩
      have hch := binomialRandom_real_chernoff_upper n p S (fun w => {s(u, w), s(v, w)}) hU
        (fun w1 hw1 w2 hw2 hne => by
          rw [Function.onFun, Finset.disjoint_left]
          intro e he1 he2
          have hw1v := (Finset.mem_erase.mp hw1).1
          have hw1u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw1).2).1
          have hw2v := (Finset.mem_erase.mp hw2).1
          have hw2u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw2).2).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
          rcases he1 with rfl | rfl <;> rcases he2 with h | h <;> rw [Sym2.eq_iff] at h
          · rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
            · exact hne rfl
            · exact hw1u rfl
          · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact huv rfl
            · exact hw2u rfl
          · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact huv.symm rfl
            · exact hw2v rfl
          · rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
            · exact hne rfl
            · exact hw1v rfl)
        (fun w H => H = {s(u, w), s(v, w)}) 1 a (by norm_num)
      refine hch.trans ?_
      have hcard2 : ∀ w ∈ S, ({s(u, w), s(v, w)} : Finset (Sym2 (Fin n))).card = 2 := by
        intro w hw
        apply Finset.card_pair
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv h1
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1 h1.symm
      have hsum_eq : ∑ w ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {s(u, w), s(v, w)} = {s(u, w), s(v, w)}} =
          (S.card : ℝ) * (p : ℝ) ^ 2 := by
        have ht : ∀ w ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
            {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {s(u, w), s(v, w)} = {s(u, w), s(v, w)}} =
            (p : ℝ) ^ 2 := by
          intro w hw
          have hall := binomialRandom_real_all_edges n p {s(u, w), s(v, w)} (hU w hw)
          have heq_s : {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {s(u, w), s(v, w)} = {s(u, w), s(v, w)}} =
              {G : SimpleGraph (Fin n) | {s(u, w), s(v, w)} ⊆ edgeFinset n G} := by
            ext G; simp
          rw [heq_s, hall, hcard2 w hw]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      have hS_le : (S.card : ℝ) ≤ (n : ℝ) := by
        have : S.card ≤ n := (Finset.card_le_univ _).trans (by simp)
        exact_mod_cast this
      have hp2 : (p : ℝ) ^ 2 = (n : ℝ) ^ (-(1 : ℝ)) := by
        rw [hp_eq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
      have hμ_le : (S.card : ℝ) * (p : ℝ) ^ 2 ≤ 1 := by
        rw [hp2]
        calc (S.card : ℝ) * (n : ℝ) ^ (-(1 : ℝ))
          _ ≤ (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) :=
              mul_le_mul_of_nonneg_right hS_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          _ = 1 := by
              rw [Real.rpow_neg_one, mul_inv_cancel₀ (by exact_mod_cast (by omega : n ≠ 0))]
      have hrpow : (n : ℝ) ^ (-(20 : ℝ)) = Real.exp (-20 * Real.log (n : ℝ)) := by
        rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < n))]; ring_nf
      rw [hrpow]
      apply Real.exp_le_exp.mpr
      have he_le : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
      have hnn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hμ_nn : 0 ≤ (S.card : ℝ) * (p : ℝ) ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      have h1 : (Real.exp 1 - 1) * ((S.card : ℝ) * (p : ℝ) ^ 2) ≤ 2 := by nlinarith
      dsimp only [a]; linarith
    · have hempty : {G : SimpleGraph (Fin n) | u ≠ v ∧
          a ≤ ((Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card : ℝ)} = ∅ := by
        ext G; simp [huv]
      rw [hempty, measureReal_empty]
      exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  calc ∑ uv ∈ Finset.univ, _
    _ ≤ ∑ _uv ∈ (Finset.univ : Finset (Fin n × Fin n)), (n : ℝ) ^ (-(20 : ℝ)) := Finset.sum_le_sum hterm
    _ = ((n * n : ℕ) : ℝ) * (n : ℝ) ^ (-(20 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    _ = (n : ℝ) ^ (-(18 : ℝ)) := by
        have hnn : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
          push_cast; rw [Real.rpow_two, sq]
        rw [hnn, ← Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]; norm_num

/-- Ordered pairs `(w1, w2)` with `w1 ~ x`, `w2 ~ y`, `w1 ~ w2` in edge set `H`. -/
def triEdges2 {n : ℕ} (x y : Fin n) (H : Finset (Sym2 (Fin n))) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
    s(p.1, x) ∈ H ∧ s(p.2, y) ∈ H ∧ s(p.1, p.2) ∈ H

/-- All triangle-witnesses `w3` for `(x, y)` in edge set `H`. -/
def allTriWitnesses2 {n : ℕ} (x y : Fin n) (H : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun w3 =>
    ∃ p ∈ triEdges2 x y H, s(p.1, w3) ∈ H ∧ s(p.2, w3) ∈ H

/-- Global event 5: for every `x ≠ y`, `|triEdges2 x y (edgeFinset n G)| ≤ 36 * n^{1/2}`. -/
def GoodXYEdges2 (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ x y : Fin n, x ≠ y →
    ((triEdges2 x y (edgeFinset n G)).card : ℝ) ≤ 36 * (n : ℝ) ^ ((1 : ℝ) / 2)

/-- Global event 6: for every `x ≠ y`, `|allTriWitnesses2 x y (edgeFinset n G)| ≤ 136 * n^{1/2}`. -/
def GoodXYTri2 (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ x y : Fin n, x ≠ y →
    ((allTriWitnesses2 x y (edgeFinset n G)).card : ℝ) ≤ 136 * (n : ℝ) ^ ((1 : ℝ) / 2)

lemma prob_not_GoodXYEdges2_le {n : ℕ} (hn : 4 ≤ n) (hα : (0 : ℝ) < (1 : ℝ) / 2) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / 2) hα).real
      {G : SimpleGraph (Fin n) | GoodDegAll2 n G ∧ ¬ GoodXYEdges2 n G} ≤
      (n : ℝ) ^ 2 * Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / 2) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  have hp_eq : (p : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / 2)) := rfl
  have hsub : {G : SimpleGraph (Fin n) | GoodDegAll2 n G ∧ ¬ GoodXYEdges2 n G} ⊆
      ⋃ xy ∈ (Finset.univ : Finset (Fin n × Fin n)),
        {G : SimpleGraph (Fin n) | xy.1 ≠ xy.2 ∧ GoodDegAll2 n G ∧
          36 * (n : ℝ) ^ ((1 : ℝ) / 2) < ((triEdges2 xy.1 xy.2 (edgeFinset n G)).card : ℝ)} := by
    intro G ⟨hdeg, hbad⟩
    simp only [GoodXYEdges2, not_forall, not_le] at hbad
    obtain ⟨x, y, hxy, hgt⟩ := hbad
    exact Set.mem_biUnion (Finset.mem_univ (x, y)) ⟨hxy, hdeg, hgt⟩
  have hmono := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub)
  rw [← measureReal_def, ← measureReal_def] at hmono
  refine hmono.trans ((measureReal_biUnion_finset_le p Finset.univ _).trans ?_)
  have hterm : ∀ xy ∈ (Finset.univ : Finset (Fin n × Fin n)),
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | xy.1 ≠ xy.2 ∧ GoodDegAll2 n G ∧
          36 * (n : ℝ) ^ ((1 : ℝ) / 2) < ((triEdges2 xy.1 xy.2 (edgeFinset n G)).card : ℝ)} ≤
      Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
    intro ⟨x, y⟩ _
    by_cases hxy : x ≠ y
    · set Uxy : Finset (Sym2 (Fin n)) := (allEdges n).filter (fun e => x ∈ e ∨ y ∈ e)
      set Urest : Finset (Sym2 (Fin n)) := allEdges n \ Uxy
      have hUxy_sub : Uxy ⊆ allEdges n := Finset.filter_subset _ _
      have hUrest_sub : Urest ⊆ allEdges n := Finset.sdiff_subset
      have hdisj : Disjoint Uxy Urest := Finset.sdiff_disjoint.symm
      let Nx : Finset (Sym2 (Fin n)) → Finset (Fin n) := fun H =>
        Finset.univ.filter (fun w => s(x, w) ∈ H)
      let Ny : Finset (Sym2 (Fin n)) → Finset (Fin n) := fun H =>
        Finset.univ.filter (fun w => s(y, w) ∈ H)
      let Cand : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) := fun H =>
        Urest.filter (fun e => ∃ w1 ∈ Nx H, ∃ w2 ∈ Ny H, e = s(w1, w2))
      let A : Finset (Sym2 (Fin n)) → Prop := fun H =>
        ((Nx H).card : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) ∧
        ((Ny H).card : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2)
      let B : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop := fun H1 H2 =>
        16 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (((Cand H1).filter (fun e => e ∈ H2)).card : ℝ)
      have hsub_AB : {G : SimpleGraph (Fin n) | x ≠ y ∧ GoodDegAll2 n G ∧
            36 * (n : ℝ) ^ ((1 : ℝ) / 2) < ((triEdges2 x y (edgeFinset n G)).card : ℝ)} ⊆
          {G : SimpleGraph (Fin n) | A (edgeFinset n G ∩ Uxy) ∧ B (edgeFinset n G ∩ Uxy) (edgeFinset n G ∩ Urest)} := by
        intro G ⟨_, hdeg, hgt⟩
        have hNx_eq : Nx (edgeFinset n G ∩ Uxy) = Finset.univ.filter (fun w => G.Adj x w) := by
          ext w; simp only [Nx, Uxy, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
            mem_edgeFinset, mem_allEdges, Sym2.mk_isDiag_iff, Sym2.mem_mk_left, true_or, and_true]
          exact ⟨fun h => h.1, fun h => ⟨h, G.ne_of_adj h⟩⟩
        have hNy_eq : Ny (edgeFinset n G ∩ Uxy) = Finset.univ.filter (fun w => G.Adj y w) := by
          ext w; simp only [Ny, Uxy, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
            mem_edgeFinset, mem_allEdges, Sym2.mk_isDiag_iff, Sym2.mem_mk_left, or_true, and_true]
          exact ⟨fun h => h.1, fun h => ⟨h, G.ne_of_adj h⟩⟩
        refine ⟨⟨by rw [hNx_eq]; exact hdeg x, by rw [hNy_eq]; exact hdeg y⟩, ?_⟩
        -- Bound `|triEdges2 x y (edgeFinset n G)| ≤ 2 * |(Cand (G ∩ Uxy)).filter (· ∈ G ∩ Urest)| + |Nx| + |Ny|`
        set Ehit := (Cand (edgeFinset n G ∩ Uxy)).filter (fun e => e ∈ edgeFinset n G ∩ Urest)
        have hcover_tri : triEdges2 x y (edgeFinset n G) ⊆
            (Ehit.biUnion fun e => (Finset.univ : Finset (Fin n × Fin n)).filter fun p => s(p.1, p.2) = e) ∪
            ((Nx (edgeFinset n G ∩ Uxy)).image (fun w1 => (w1, x))) ∪
            ((Ny (edgeFinset n G ∩ Uxy)).image (fun w2 => (y, w2))) := by
          intro ⟨w1, w2⟩ hp
          simp only [triEdges2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          obtain ⟨h1, h2, h12⟩ := hp
          have hw1 : w1 ∈ Nx (edgeFinset n G ∩ Uxy) := by
            rw [hNx_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_edgeFinset.mp h1).symm⟩
          have hw2 : w2 ∈ Ny (edgeFinset n G ∩ Uxy) := by
            rw [hNy_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_edgeFinset.mp h2).symm⟩
          by_cases h1y : w1 = y
          · subst h1y
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw2)
          · by_cases h2x : w2 = x
            · subst h2x
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw1))
            · have h1x : w1 ≠ x := (G.ne_of_adj (mem_edgeFinset.mp h1))
              have h2y : w2 ≠ y := (G.ne_of_adj (mem_edgeFinset.mp h2))
              have hmem_rest : s(w1, w2) ∈ Urest := by
                rw [Finset.mem_sdiff]
                refine ⟨edgeFinset_subset_allEdges n G h12, ?_⟩
                simp only [Uxy, Finset.mem_filter, Sym2.mem_iff, not_and, not_or]
                intro _
                exact ⟨⟨h1x.symm, Ne.symm h2x⟩, ⟨Ne.symm h1y, h2y.symm⟩⟩
              have hmem_cand : s(w1, w2) ∈ Cand (edgeFinset n G ∩ Uxy) :=
                Finset.mem_filter.mpr ⟨hmem_rest, w1, hw1, w2, hw2, rfl⟩
              have hmem_hit : s(w1, w2) ∈ Ehit :=
                Finset.mem_filter.mpr ⟨hmem_cand, Finset.mem_inter.mpr ⟨h12, hmem_rest⟩⟩
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨s(w1, w2), hmem_hit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩))
        have hpair_le2 : ∀ e ∈ Ehit,
            ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => s(p.1, p.2) = e).card ≤ 2 := by
          intro e _
          induction e using Sym2.ind with
          | _ a b =>
            have hsub2 : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => s(p.1, p.2) = s(a, b)) ⊆
                {(a, b), (b, a)} := by
              intro ⟨u, v⟩ huv
              have heq := (Finset.mem_filter.mp huv).2
              rw [Sym2.eq_iff] at heq
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
              exact heq
            exact (Finset.card_le_card hsub2).trans (Finset.card_le_two)
        have hcard_tri : (triEdges2 x y (edgeFinset n G)).card ≤
            2 * Ehit.card + (Nx (edgeFinset n G ∩ Uxy)).card + (Ny (edgeFinset n G ∩ Uxy)).card := by
          have h1 := (Finset.card_le_card hcover_tri).trans (Finset.card_union_le _ _)
          have h2 := Finset.card_union_le
            (Ehit.biUnion fun e => (Finset.univ : Finset (Fin n × Fin n)).filter fun p => s(p.1, p.2) = e)
            ((Nx (edgeFinset n G ∩ Uxy)).image (fun w1 => (w1, x)))
          have h3 : (Ehit.biUnion fun e => (Finset.univ : Finset (Fin n × Fin n)).filter fun p => s(p.1, p.2) = e).card ≤
              2 * Ehit.card := by
            calc _ ≤ ∑ e ∈ Ehit, ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => s(p.1, p.2) = e).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _e ∈ Ehit, 2 := Finset.sum_le_sum hpair_le2
              _ = 2 * Ehit.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          have h4 : ((Nx (edgeFinset n G ∩ Uxy)).image (fun w1 => (w1, x))).card ≤ (Nx (edgeFinset n G ∩ Uxy)).card :=
            Finset.card_image_le
          have h5 : ((Ny (edgeFinset n G ∩ Uxy)).image (fun w2 => (y, w2))).card ≤ (Ny (edgeFinset n G ∩ Uxy)).card :=
            Finset.card_image_le
          omega
        have hcard_tri_r : ((triEdges2 x y (edgeFinset n G)).card : ℝ) ≤
            2 * (Ehit.card : ℝ) + ((Nx (edgeFinset n G ∩ Uxy)).card : ℝ) + ((Ny (edgeFinset n G ∩ Uxy)).card : ℝ) := by
          exact_mod_cast hcard_tri
        have hdx : ((Nx (edgeFinset n G ∩ Uxy)).card : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [hNx_eq]; exact hdeg x
        have hdy : ((Ny (edgeFinset n G ∩ Uxy)).card : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [hNy_eq]; exact hdeg y
        dsimp only [B]
        linarith
      have hmono_xy := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub_AB)
      rw [← measureReal_def, ← measureReal_def] at hmono_xy
      refine hmono_xy.trans ?_
      refine binomialRandom_real_cond_le n p Uxy Urest hUxy_sub hUrest_sub hdisj A B
        (Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2))) (Real.exp_nonneg _) ?_
      intro H1 _ ⟨hNx_le, hNy_le⟩
      have hCand_sub : Cand H1 ⊆ Urest := Finset.filter_subset _ _
      have hCand_all : ∀ e ∈ Cand H1, ({e} : Finset (Sym2 (Fin n))) ⊆ allEdges n := fun e he =>
        Finset.singleton_subset_iff.mpr (hUrest_sub (hCand_sub he))
      have hset_eq : {G : SimpleGraph (Fin n) | B H1 (edgeFinset n G ∩ Urest)} =
          {G : SimpleGraph (Fin n) | 16 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
            (((Cand H1).filter (fun e => edgeFinset n G ∩ {e} = {e})).card : ℝ)} := by
        ext G
        have hf : (Cand H1).filter (fun e => e ∈ edgeFinset n G ∩ Urest) =
            (Cand H1).filter (fun e => edgeFinset n G ∩ {e} = {e}) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_inter, Finset.inter_eq_right, Finset.singleton_subset_iff]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hCand_sub h1⟩⟩
        simp only [Set.mem_ofPred_eq, B, hf]
      rw [hset_eq]
      have hch := binomialRandom_real_chernoff_upper n p (Cand H1) (fun e => {e}) hCand_all
        (fun e1 _ e2 _ hne => Finset.disjoint_singleton.mpr hne)
        (fun e H => H = {e}) 1 (16 * (n : ℝ) ^ ((1 : ℝ) / 2)) (by norm_num)
      refine hch.trans ?_
      have hsum_eq : ∑ e ∈ Cand H1, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {e} = {e}} = ((Cand H1).card : ℝ) * (p : ℝ) := by
        have ht : ∀ e ∈ Cand H1, (SimpleGraph.binomialRandom (Fin n) p).real
            {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {e} = {e}} = (p : ℝ) := by
          intro e he
          have hall := binomialRandom_real_all_edges n p {e} (hCand_all e he)
          have heq_s : {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {e} = {e}} =
              {G : SimpleGraph (Fin n) | {e} ⊆ edgeFinset n G} := by
            ext G; simp
          rw [heq_s, hall]; simp
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      have hCand_card : ((Cand H1).card : ℝ) ≤ 4 * (n : ℝ) := by
        have hsub_img : Cand H1 ⊆ ((Nx H1) ×ˢ (Ny H1)).image (fun p => s(p.1, p.2)) := by
          intro e he
          obtain ⟨_, w1, hw1, w2, hw2, rfl⟩ := Finset.mem_filter.mp he
          exact Finset.mem_image.mpr ⟨(w1, w2), Finset.mem_product.mpr ⟨hw1, hw2⟩, rfl⟩
        have hc1 : (Cand H1).card ≤ (Nx H1).card * (Ny H1).card :=
          (Finset.card_le_card hsub_img).trans (Finset.card_image_le.trans (by rw [Finset.card_product]))
        have hc2 : ((Cand H1).card : ℝ) ≤ ((Nx H1).card : ℝ) * ((Ny H1).card : ℝ) := by exact_mod_cast hc1
        have hsq : ((n : ℝ) ^ ((1 : ℝ) / 2)) * ((n : ℝ) ^ ((1 : ℝ) / 2)) = (n : ℝ) := by
          rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]; norm_num
        calc ((Cand H1).card : ℝ)
          _ ≤ ((Nx H1).card : ℝ) * ((Ny H1).card : ℝ) := hc2
          _ ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) * (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
              mul_le_mul hNx_le hNy_le (Nat.cast_nonneg _) (by positivity)
          _ = 4 * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by ring
          _ = 4 * (n : ℝ) := by rw [hsq]
      have hmul : (n : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2)) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num : (1 : ℝ) + -((1 : ℝ) / 2) ≠ 0)]
        norm_num
      have hμ_le : ((Cand H1).card : ℝ) * (p : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [hp_eq]
        calc ((Cand H1).card : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2))
          _ ≤ (4 * (n : ℝ)) * (n : ℝ) ^ (-((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right hCand_card (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          _ = 4 * ((n : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by ring
          _ = 4 * (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [hmul]
      apply Real.exp_le_exp.mpr
      have he_le : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
      have hnn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hμ_nn : 0 ≤ ((Cand H1).card : ℝ) * (p : ℝ) := mul_nonneg (Nat.cast_nonneg _) p.2.1
      have h1 : (Real.exp 1 - 1) * (((Cand H1).card : ℝ) * (p : ℝ)) ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        nlinarith
      linarith
    · have hempty : {G : SimpleGraph (Fin n) | x ≠ y ∧ GoodDegAll2 n G ∧
          36 * (n : ℝ) ^ ((1 : ℝ) / 2) < ((triEdges2 x y (edgeFinset n G)).card : ℝ)} = ∅ := by
        ext G; simp [hxy]
      rw [hempty, measureReal_empty]
      exact Real.exp_nonneg _
  calc ∑ xy ∈ Finset.univ, _
    _ ≤ ∑ _xy ∈ (Finset.univ : Finset (Fin n × Fin n)), Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
        Finset.sum_le_sum hterm
    _ = ((n * n : ℕ) : ℝ) * Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    _ = (n : ℝ) ^ 2 * Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by push_cast; ring

lemma prob_not_GoodXYTri2_le {n : ℕ} (hn : 4 ≤ n) (hα : (0 : ℝ) < (1 : ℝ) / 2) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / 2) hα).real
      {G : SimpleGraph (Fin n) | GoodDegAll2 n G ∧ GoodXYEdges2 n G ∧ ¬ GoodXYTri2 n G} ≤
      (n : ℝ) ^ 2 * Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / 2) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  have hp_eq : (p : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / 2)) := rfl
  have hsub : {G : SimpleGraph (Fin n) | GoodDegAll2 n G ∧ GoodXYEdges2 n G ∧ ¬ GoodXYTri2 n G} ⊆
      ⋃ xy ∈ (Finset.univ : Finset (Fin n × Fin n)),
        {G : SimpleGraph (Fin n) | xy.1 ≠ xy.2 ∧ GoodDegAll2 n G ∧ GoodXYEdges2 n G ∧
          136 * (n : ℝ) ^ ((1 : ℝ) / 2) < ((allTriWitnesses2 xy.1 xy.2 (edgeFinset n G)).card : ℝ)} := by
    intro G ⟨hdeg, hedg, hbad⟩
    simp only [GoodXYTri2, not_forall, not_le] at hbad
    obtain ⟨x, y, hxy, hgt⟩ := hbad
    exact Set.mem_biUnion (Finset.mem_univ (x, y)) ⟨hxy, hdeg, hedg, hgt⟩
  have hmono := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub)
  rw [← measureReal_def, ← measureReal_def] at hmono
  refine hmono.trans ((measureReal_biUnion_finset_le p Finset.univ _).trans ?_)
  have hterm : ∀ xy ∈ (Finset.univ : Finset (Fin n × Fin n)),
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | xy.1 ≠ xy.2 ∧ GoodDegAll2 n G ∧ GoodXYEdges2 n G ∧
          136 * (n : ℝ) ^ ((1 : ℝ) / 2) < ((allTriWitnesses2 xy.1 xy.2 (edgeFinset n G)).card : ℝ)} ≤
      Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
    intro ⟨x, y⟩ _
    by_cases hxy : x ≠ y
    · set Uxy : Finset (Sym2 (Fin n)) := (allEdges n).filter (fun e => x ∈ e ∨ y ∈ e)
      have hUxy_sub : Uxy ⊆ allEdges n := Finset.filter_subset _ _
      let Nxy : Finset (Sym2 (Fin n)) → Finset (Fin n) := fun Hbase =>
        ({x, y} : Finset (Fin n)) ∪
        Finset.univ.filter (fun w => s(x, w) ∈ Hbase) ∪
        Finset.univ.filter (fun w => s(y, w) ∈ Hbase)
      let Ucut : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) := fun Hbase =>
        (allEdges n \ Uxy).filter (fun e =>
          (∃ w ∈ Finset.univ \ Nxy Hbase, w ∈ e) ∧ (∃ u ∈ Nxy Hbase, u ∈ e))
      have hUcut : ∀ Hbase ⊆ Uxy, Ucut Hbase ⊆ allEdges n \ Uxy := fun _ _ => Finset.filter_subset _ _
      let A : Finset (Sym2 (Fin n)) → Prop := fun Hout =>
        ((Nxy (Hout ∩ Uxy)).card : ℝ) ≤ 2 + 4 * (n : ℝ) ^ ((1 : ℝ) / 2) ∧
        ((triEdges2 x y Hout).card : ℝ) ≤ 36 * (n : ℝ) ^ ((1 : ℝ) / 2)
      let B : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop := fun Hout Hcut =>
        128 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
          (((Finset.univ \ Nxy (Hout ∩ Uxy)).filter (fun w3 =>
            ∃ pq ∈ triEdges2 x y Hout, s(pq.1, w3) ∈ Hcut ∧ s(pq.2, w3) ∈ Hcut)).card : ℝ)
      have hsub_AB : {G : SimpleGraph (Fin n) | x ≠ y ∧ GoodDegAll2 n G ∧ GoodXYEdges2 n G ∧
            136 * (n : ℝ) ^ ((1 : ℝ) / 2) < ((allTriWitnesses2 x y (edgeFinset n G)).card : ℝ)} ⊆
          {G : SimpleGraph (Fin n) |
            let Hbase := edgeFinset n G ∩ Uxy
            let Uout := allEdges n \ Ucut Hbase
            A (edgeFinset n G ∩ Uout) ∧ B (edgeFinset n G ∩ Uout) (edgeFinset n G ∩ Ucut Hbase)} := by
        intro G ⟨_, hdeg, hedg, hgt⟩
        set Hbase := edgeFinset n G ∩ Uxy
        set Uout := allEdges n \ Ucut Hbase
        set Hout := edgeFinset n G ∩ Uout
        set Hcut := edgeFinset n G ∩ Ucut Hbase
        have hUxy_sub_out : Uxy ⊆ Uout := by
          intro e he
          refine Finset.mem_sdiff.mpr ⟨hUxy_sub he, ?_⟩
          intro hc; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).2 he
        have hHout_base : Hout ∩ Uxy = Hbase := by
          dsimp only [Hout, Hbase]
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hUxy_sub_out]
        -- All edges in `triEdges2 x y (edgeFinset n G)` lie in `Uout` (both endpoints in `Nxy Hbase`)
        have htri_eq : triEdges2 x y Hout = triEdges2 x y (edgeFinset n G) := by
          ext ⟨w1, w2⟩
          simp only [triEdges2, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2, h12⟩
            exact ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1, (Finset.mem_inter.mp h12).1⟩
          · rintro ⟨h1, h2, h12⟩
            have h1b : s(x, w1) ∈ Hbase := Finset.mem_inter.mpr ⟨by simpa [Sym2.eq_swap] using h1,
              Finset.mem_filter.mpr ⟨by simpa [Sym2.eq_swap] using edgeFinset_subset_allEdges n G h1,
                Or.inl (Sym2.mem_mk_left x w1)⟩⟩
            have h2b : s(y, w2) ∈ Hbase := Finset.mem_inter.mpr ⟨by simpa [Sym2.eq_swap] using h2,
              Finset.mem_filter.mpr ⟨by simpa [Sym2.eq_swap] using edgeFinset_subset_allEdges n G h2,
                Or.inr (Sym2.mem_mk_left y w2)⟩⟩
            have hw1N : w1 ∈ Nxy Hbase := Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1b⟩))
            have hw2N : w2 ∈ Nxy Hbase := Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2b⟩)
            have h12_out : s(w1, w2) ∈ Uout := by
              refine Finset.mem_sdiff.mpr ⟨edgeFinset_subset_allEdges n G h12, ?_⟩
              intro hc
              obtain ⟨_, ⟨w, hw, hwm⟩, _⟩ := Finset.mem_filter.mp hc
              rw [Sym2.mem_iff] at hwm
              rcases hwm with rfl | rfl
              · exact (Finset.mem_sdiff.mp hw).2 hw1N
              · exact (Finset.mem_sdiff.mp hw).2 hw2N
            exact ⟨Finset.mem_inter.mpr ⟨h1, hUxy_sub_out (by simpa [Sym2.eq_swap] using (Finset.mem_inter.mp h1b).2)⟩,
              Finset.mem_inter.mpr ⟨h2, hUxy_sub_out (by simpa [Sym2.eq_swap] using (Finset.mem_inter.mp h2b).2)⟩,
              Finset.mem_inter.mpr ⟨h12, h12_out⟩⟩
        have hNxy_card : ((Nxy Hbase).card : ℝ) ≤ 2 + 4 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
          have hNx_eq : Finset.univ.filter (fun w => s(x, w) ∈ Hbase) = Finset.univ.filter (fun w => G.Adj x w) := by
            ext w; simp only [Hbase, Uxy, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
              mem_edgeFinset, mem_allEdges, Sym2.mk_isDiag_iff, Sym2.mem_mk_left, true_or, and_true]
            exact ⟨fun h => h.1, fun h => ⟨h, G.ne_of_adj h⟩⟩
          have hNy_eq : Finset.univ.filter (fun w => s(y, w) ∈ Hbase) = Finset.univ.filter (fun w => G.Adj y w) := by
            ext w; simp only [Hbase, Uxy, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
              mem_edgeFinset, mem_allEdges, Sym2.mk_isDiag_iff, Sym2.mem_mk_left, or_true, and_true]
            exact ⟨fun h => h.1, fun h => ⟨h, G.ne_of_adj h⟩⟩
          have h1 : (Nxy Hbase).card ≤ ({x, y} : Finset (Fin n)).card +
              (Finset.univ.filter (fun w => G.Adj x w)).card +
              (Finset.univ.filter (fun w => G.Adj y w)).card := by
            dsimp only [Nxy]
            rw [hNx_eq, hNy_eq]
            exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          have h2 : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
          have h3 : ((Nxy Hbase).card : ℝ) ≤ 2 + ((Finset.univ.filter (fun w => G.Adj x w)).card : ℝ) +
              ((Finset.univ.filter (fun w => G.Adj y w)).card : ℝ) := by
            have : (Nxy Hbase).card ≤ 2 + (Finset.univ.filter (fun w => G.Adj x w)).card +
                (Finset.univ.filter (fun w => G.Adj y w)).card := by omega
            exact_mod_cast this
          linarith [hdeg x, hdeg y]
        refine ⟨⟨by rw [hHout_base]; exact hNxy_card, by rw [htri_eq]; exact hedg x y hxy⟩, ?_⟩
        -- Every `w3 ∈ allTriWitnesses2 x y (edgeFinset n G) \ Nxy Hbase` satisfies the `B` predicate
        have hsub_w3 : allTriWitnesses2 x y (edgeFinset n G) \ Nxy Hbase ⊆
            (Finset.univ \ Nxy Hbase).filter (fun w3 =>
              ∃ pq ∈ triEdges2 x y Hout, s(pq.1, w3) ∈ Hcut ∧ s(pq.2, w3) ∈ Hcut) := by
          intro w3 hw3
          have ⟨hw3_tri, hw3_notN⟩ := Finset.mem_sdiff.mp hw3
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw3_notN⟩, ?_⟩
          obtain ⟨⟨w1, w2⟩, hp, h1w, h2w⟩ := (Finset.mem_filter.mp hw3_tri).2
          have hp_out : (w1, w2) ∈ triEdges2 x y Hout := by rw [htri_eq]; exact hp
          have ⟨h1x, h2y, _⟩ := (Finset.mem_filter.mp hp).2
          have hw1N : w1 ∈ Nxy Hbase := Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mpr ⟨by simpa [Sym2.eq_swap] using h1x,
              Finset.mem_filter.mpr ⟨by simpa [Sym2.eq_swap] using edgeFinset_subset_allEdges n G h1x,
                Or.inl (Sym2.mem_mk_left x w1)⟩⟩⟩))
          have hw2N : w2 ∈ Nxy Hbase := Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mpr ⟨by simpa [Sym2.eq_swap] using h2y,
              Finset.mem_filter.mpr ⟨by simpa [Sym2.eq_swap] using edgeFinset_subset_allEdges n G h2y,
                Or.inr (Sym2.mem_mk_left y w2)⟩⟩⟩)
          have hw1_notxy : w1 ≠ x ∧ w1 ≠ y := by
            refine ⟨G.ne_of_adj (mem_edgeFinset.mp h1x), ?_⟩
            intro h
            rw [h] at h1w
            exact hw3_notN (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_inter.mpr ⟨h1w, Finset.mem_filter.mpr ⟨edgeFinset_subset_allEdges n G h1w,
                Or.inr (Sym2.mem_mk_left y w3)⟩⟩⟩))
          have hw2_notxy : w2 ≠ x ∧ w2 ≠ y := by
            refine ⟨?_, G.ne_of_adj (mem_edgeFinset.mp h2y)⟩
            intro h
            rw [h] at h2w
            exact hw3_notN (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_inter.mpr ⟨h2w, Finset.mem_filter.mpr ⟨edgeFinset_subset_allEdges n G h2w,
                  Or.inl (Sym2.mem_mk_left x w3)⟩⟩⟩)))
          have hw3_notxy : w3 ≠ x ∧ w3 ≠ y :=
            ⟨fun h => hw3_notN (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h]))),
             fun h => hw3_notN (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h])))⟩
          have h1w_cut : s(w1, w3) ∈ Ucut Hbase := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨edgeFinset_subset_allEdges n G h1w, ?_⟩,
              ⟨w3, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw3_notN⟩, Sym2.mem_mk_right w1 w3⟩,
              ⟨w1, hw1N, Sym2.mem_mk_left w1 w3⟩⟩
            simp only [Uxy, Finset.mem_filter, Sym2.mem_iff, not_and, not_or]
            intro _
            exact ⟨⟨hw1_notxy.1.symm, hw3_notxy.1.symm⟩, ⟨hw1_notxy.2.symm, hw3_notxy.2.symm⟩⟩
          have h2w_cut : s(w2, w3) ∈ Ucut Hbase := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨edgeFinset_subset_allEdges n G h2w, ?_⟩,
              ⟨w3, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw3_notN⟩, Sym2.mem_mk_right w2 w3⟩,
              ⟨w2, hw2N, Sym2.mem_mk_left w2 w3⟩⟩
            simp only [Uxy, Finset.mem_filter, Sym2.mem_iff, not_and, not_or]
            intro _
            exact ⟨⟨hw2_notxy.1.symm, hw3_notxy.1.symm⟩, ⟨hw2_notxy.2.symm, hw3_notxy.2.symm⟩⟩
          exact ⟨(w1, w2), hp_out, Finset.mem_inter.mpr ⟨h1w, h1w_cut⟩, Finset.mem_inter.mpr ⟨h2w, h2w_cut⟩⟩
        have hcard_sdiff : ((allTriWitnesses2 x y (edgeFinset n G)).card : ℝ) - ((Nxy Hbase).card : ℝ) ≤
            ((allTriWitnesses2 x y (edgeFinset n G) \ Nxy Hbase).card : ℝ) := by
          have h1 := Finset.le_card_sdiff (Nxy Hbase) (allTriWitnesses2 x y (edgeFinset n G))
          have h2 : (allTriWitnesses2 x y (edgeFinset n G)).card ≤
              (allTriWitnesses2 x y (edgeFinset n G) \ Nxy Hbase).card + (Nxy Hbase).card := by omega
          have h3 : ((allTriWitnesses2 x y (edgeFinset n G)).card : ℝ) ≤
              ((allTriWitnesses2 x y (edgeFinset n G) \ Nxy Hbase).card : ℝ) + ((Nxy Hbase).card : ℝ) := by
            exact_mod_cast h2
          linarith
        have hle_B : ((allTriWitnesses2 x y (edgeFinset n G) \ Nxy Hbase).card : ℝ) ≤
            (((Finset.univ \ Nxy Hbase).filter (fun w3 =>
              ∃ pq ∈ triEdges2 x y Hout, s(pq.1, w3) ∈ Hcut ∧ s(pq.2, w3) ∈ Hcut)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub_w3)
        have h2_le_4sq : (2 : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
          have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
          linarith
        dsimp only [B]
        rw [hHout_base]
        linarith
      have hmono_xy := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub_AB)
      rw [← measureReal_def, ← measureReal_def] at hmono_xy
      refine hmono_xy.trans ?_
      refine binomialRandom_real_cond_dyn_le n p Uxy hUxy_sub Ucut hUcut A B
        (Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2))) (Real.exp_nonneg _) ?_
      intro Hbase hHb Hout hHo hHb_eq ⟨_, htri_le⟩
      set S := Finset.univ \ Nxy Hbase
      set Ustar : Fin n → Finset (Sym2 (Fin n)) := fun w3 =>
        (Ucut Hbase).filter (fun e => w3 ∈ e)
      have hUstar_sub : ∀ w3 ∈ S, Ustar w3 ⊆ allEdges n := fun w3 _ =>
        (Finset.filter_subset _ _).trans ((hUcut Hbase hHb).trans Finset.sdiff_subset)
      have hUstar_disj : (S : Set (Fin n)).PairwiseDisjoint Ustar := by
        intro w1 hw1 w2 hw2 hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e he1 he2
        have ⟨hcut, hw1e⟩ := Finset.mem_filter.mp he1
        have hw2e := (Finset.mem_filter.mp he2).2
        obtain ⟨_, _, ⟨u, huN, hue⟩⟩ := Finset.mem_filter.mp hcut
        induction e using Sym2.ind with
        | _ a b =>
          rw [Sym2.mem_iff] at hw1e hw2e hue
          rcases hue with rfl | rfl
          · rcases hw1e with rfl | rfl
            · exact (Finset.mem_sdiff.mp hw1).2 huN
            · rcases hw2e with rfl | rfl
              · exact (Finset.mem_sdiff.mp hw2).2 huN
              · exact hne rfl
          · rcases hw1e with rfl | rfl
            · rcases hw2e with rfl | rfl
              · exact hne rfl
              · exact (Finset.mem_sdiff.mp hw2).2 huN
            · exact (Finset.mem_sdiff.mp hw1).2 huN
      let P : Fin n → Finset (Sym2 (Fin n)) → Prop := fun w3 H =>
        ∃ pq ∈ triEdges2 x y Hout, s(pq.1, w3) ∈ H ∧ s(pq.2, w3) ∈ H
      have hset_eq : {G : SimpleGraph (Fin n) | B Hout (edgeFinset n G ∩ Ucut Hbase)} =
          {G : SimpleGraph (Fin n) | 128 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
            ((S.filter (fun w3 => P w3 (edgeFinset n G ∩ Ustar w3))).card : ℝ)} := by
        ext G
        have hf : S.filter (fun w3 => ∃ pq ∈ triEdges2 x y Hout,
              s(pq.1, w3) ∈ edgeFinset n G ∩ Ucut Hbase ∧ s(pq.2, w3) ∈ edgeFinset n G ∩ Ucut Hbase) =
            S.filter (fun w3 => P w3 (edgeFinset n G ∩ Ustar w3)) := by
          ext w3
          simp only [Finset.mem_filter, P, Ustar, Finset.mem_inter, Sym2.mem_mk_right, and_true]
        simp only [Set.mem_ofPred_eq, B, hHb_eq, S, hf]
      rw [hset_eq]
      have hch := binomialRandom_real_chernoff_upper n p S Ustar hUstar_sub hUstar_disj P
        1 (128 * (n : ℝ) ^ ((1 : ℝ) / 2)) (by norm_num)
      refine hch.trans ?_
      -- Bound each `P(P w3 (G ∩ Ustar w3)) ≤ 36 * n^{-1/2}` via union bound over `pq ∈ triEdges2 x y Hout`
      have hPw3 : ∀ w3 ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | P w3 (edgeFinset n G ∩ Ustar w3)} ≤
          36 * (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
        intro w3 _
        have hsub_u : {G : SimpleGraph (Fin n) | P w3 (edgeFinset n G ∩ Ustar w3)} ⊆
            ⋃ pq ∈ triEdges2 x y Hout,
              {G : SimpleGraph (Fin n) | s(pq.1, w3) ∈ edgeFinset n G ∩ Ustar w3 ∧
                s(pq.2, w3) ∈ edgeFinset n G ∩ Ustar w3} := by
          intro G ⟨pq, hpq, h1, h2⟩
          exact Set.mem_biUnion hpq ⟨h1, h2⟩
        have hmo := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub_u)
        rw [← measureReal_def, ← measureReal_def] at hmo
        refine hmo.trans ((measureReal_biUnion_finset_le p (triEdges2 x y Hout) _).trans ?_)
        have hpq_term : ∀ pq ∈ triEdges2 x y Hout,
            (SimpleGraph.binomialRandom (Fin n) p).real
              {G : SimpleGraph (Fin n) | s(pq.1, w3) ∈ edgeFinset n G ∩ Ustar w3 ∧
                s(pq.2, w3) ∈ edgeFinset n G ∩ Ustar w3} ≤ (n : ℝ) ^ (-(1 : ℝ)) := by
          intro ⟨w1, w2⟩ hpq
          have h12 : s(w1, w2) ∈ Hout := (Finset.mem_filter.mp hpq).2.2.2
          have h12_ne : w1 ≠ w2 := by
            have hall := (hHo.trans Finset.sdiff_subset) h12
            rw [mem_allEdges, Sym2.mk_isDiag_iff] at hall; exact hall
          by_cases hvalid : s(w1, w3) ∈ Ustar w3 ∧ s(w2, w3) ∈ Ustar w3
          · have hsub_all : {G : SimpleGraph (Fin n) | s(w1, w3) ∈ edgeFinset n G ∩ Ustar w3 ∧
                  s(w2, w3) ∈ edgeFinset n G ∩ Ustar w3} ⊆
                {G : SimpleGraph (Fin n) | ({s(w1, w3), s(w2, w3)} : Finset (Sym2 (Fin n))) ⊆ edgeFinset n G} := by
              intro G ⟨h1, h2⟩
              simp only [Set.mem_ofPred_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩
            have hmo2 := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub_all)
            rw [← measureReal_def, ← measureReal_def] at hmo2
            refine hmo2.trans ?_
            have hsub_ae : ({s(w1, w3), s(w2, w3)} : Finset (Sym2 (Fin n))) ⊆ allEdges n := by
              rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨hUstar_sub w3 ‹_› hvalid.1, hUstar_sub w3 ‹_› hvalid.2⟩
            rw [binomialRandom_real_all_edges n p _ hsub_ae]
            have hcard2 : ({s(w1, w3), s(w2, w3)} : Finset (Sym2 (Fin n))).card = 2 := by
              apply Finset.card_pair
              intro heq; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact h12_ne h1
              · have := hUstar_sub w3 ‹_› hvalid.1
                rw [mem_allEdges, Sym2.mk_isDiag_iff] at this
                exact this (by
                  -- `w1 = w3`
                  exact h1)
            rw [hcard2, hp_eq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
            norm_num
          · have hempty : {G : SimpleGraph (Fin n) | s(w1, w3) ∈ edgeFinset n G ∩ Ustar w3 ∧
                s(w2, w3) ∈ edgeFinset n G ∩ Ustar w3} = ∅ := by
              ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨h1, h2⟩; exact hvalid ⟨(Finset.mem_inter.mp h1).2, (Finset.mem_inter.mp h2).2⟩
            rw [hempty, measureReal_empty]
            exact Real.rpow_nonneg (Nat.cast_nonneg n) _
        calc ∑ pq ∈ triEdges2 x y Hout, _
          _ ≤ ∑ _pq ∈ triEdges2 x y Hout, (n : ℝ) ^ (-(1 : ℝ)) := Finset.sum_le_sum hpq_term
          _ = ((triEdges2 x y Hout).card : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (36 * (n : ℝ) ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ (-(1 : ℝ)) :=
              mul_le_mul_of_nonneg_right htri_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          _ = 36 * (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
              rw [mul_assoc, ← Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]; norm_num
      have hμ_le : ∑ w3 ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | P w3 (edgeFinset n G ∩ Ustar w3)} ≤
          36 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have hS_le : (S.card : ℝ) ≤ (n : ℝ) := by
          have : S.card ≤ n := (Finset.card_le_univ _).trans (by simp)
          exact_mod_cast this
        have hmul : (n : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2)) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num : (1 : ℝ) + -((1 : ℝ) / 2) ≠ 0)]
          norm_num
        calc ∑ w3 ∈ S, _
          _ ≤ ∑ _w3 ∈ S, 36 * (n : ℝ) ^ (-((1 : ℝ) / 2)) := Finset.sum_le_sum hPw3
          _ = (S.card : ℝ) * (36 * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (36 * (n : ℝ) ^ (-((1 : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_right hS_le (by positivity)
          _ = 36 * ((n : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by ring
          _ = 36 * (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [hmul]
      apply Real.exp_le_exp.mpr
      have he_le : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
      have hnn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hμ_nn : 0 ≤ ∑ w3 ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | P w3 (edgeFinset n G ∩ Ustar w3)} :=
        Finset.sum_nonneg fun _ _ => measureReal_nonneg
      have h1 : (Real.exp 1 - 1) * ∑ w3 ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | P w3 (edgeFinset n G ∩ Ustar w3)} ≤ 72 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        nlinarith
      linarith
    · have hempty : {G : SimpleGraph (Fin n) | x ≠ y ∧ GoodDegAll2 n G ∧ GoodXYEdges2 n G ∧
          136 * (n : ℝ) ^ ((1 : ℝ) / 2) < ((allTriWitnesses2 x y (edgeFinset n G)).card : ℝ)} = ∅ := by
        ext G; simp [hxy]
      rw [hempty, measureReal_empty]
      exact Real.exp_nonneg _
  calc ∑ xy ∈ Finset.univ, _
    _ ≤ ∑ _xy ∈ (Finset.univ : Finset (Fin n × Fin n)), Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
        Finset.sum_le_sum hterm
    _ = ((n * n : ℕ) : ℝ) * Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    _ = (n : ℝ) ^ 2 * Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by push_cast; ring

/-! ## Part 4: Private Triangle-Witness Lower Bound for Fixed `(F, e)` -/

/-- Support vertices of a pair family `F` (for `k_r = 0`). -/
def suppVerts2 {n : ℕ} (F : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  F.biUnion fun e => Finset.univ.filter fun z => z ∈ e

lemma card_suppVerts2_le {n : ℕ} (F : Finset (Sym2 (Fin n))) :
    (suppVerts2 F).card ≤ 2 * F.card := by
  calc (suppVerts2 F).card
    _ ≤ ∑ e ∈ F, (Finset.univ.filter fun z : Fin n => z ∈ e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ F, 2 := by
        refine Finset.sum_le_sum fun e _ => ?_
        induction e using Sym2.ind with
        | _ a b =>
          have hsub : (Finset.univ.filter fun z : Fin n => z ∈ s(a, b)) ⊆ {a, b} := by
            intro z hz
            have hmem := (Finset.mem_filter.mp hz).2
            rw [Sym2.mem_iff] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hmem
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
    _ = 2 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

noncomputable def W1set2 (n : ℕ) : Finset (Fin n) :=
  (Wset2 n).filter fun w => w.val < mV2 n + (n - mV2 n) / 2

noncomputable def W2set2 (n : ℕ) : Finset (Fin n) :=
  Wset2 n \ W1set2 n

lemma card_W1set2_eq {n : ℕ} (hn : 16 ≤ n) : (W1set2 n).card = (n - mV2 n) / 2 := by
  have hm_le : mV2 n ≤ n := by
    have hsq : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      calc (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    have hfl : (mV2 n : ℝ) ≤ (n : ℝ) := by
      dsimp only [mV2]
      have := Nat.floor_le (a := (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2)) (by positivity)
      linarith
    exact_mod_cast hfl
  have himg : (W1set2 n).image Fin.val = Finset.Ico (mV2 n) (mV2 n + (n - mV2 n) / 2) := by
    ext k
    simp only [Finset.mem_image, W1set2, Wset2, Vset2, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_lt, Finset.mem_Ico]
    constructor
    · rintro ⟨w, ⟨hge, hlt⟩, rfl⟩; exact ⟨hge, hlt⟩
    · rintro ⟨hge, hlt⟩
      exact ⟨⟨k, by omega⟩, ⟨hge, hlt⟩, rfl⟩
  calc (W1set2 n).card = ((W1set2 n).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ = (Finset.Ico (mV2 n) (mV2 n + (n - mV2 n) / 2)).card := by rw [himg]
    _ = (n - mV2 n) / 2 := by rw [Nat.card_Ico]; omega

lemma card_W2set2_eq {n : ℕ} (hn : 16 ≤ n) : (W2set2 n).card = (n - mV2 n) - (n - mV2 n) / 2 := by
  have hsub : W1set2 n ⊆ Wset2 n := Finset.filter_subset _ _
  have hW : (Wset2 n).card = n - mV2 n := by
    rw [Wset2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_Vset2_eq (by omega)]
  rw [W2set2, Finset.card_sdiff_of_subset hsub, hW, card_W1set2_eq hn]

/-- Private neighbors of `z ∈ suppVerts2 F` inside `W1set2 n \ suppVerts2 F`. -/
noncomputable def privN1 {n : ℕ} (F : Finset (Sym2 (Fin n))) (z : Fin n)
    (H : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  (W1set2 n \ suppVerts2 F).filter fun w =>
    s(w, z) ∈ H ∧ ∀ z' ∈ suppVerts2 F \ {z}, s(w, z') ∉ H

/-- Edges between `privN1 F x H` and `privN1 F y H`. -/
noncomputable def privEdges1 {n : ℕ} (F : Finset (Sym2 (Fin n))) (x y : Fin n)
    (H : Finset (Sym2 (Fin n))) : Finset (Fin n × Fin n) :=
  (privN1 F x H ×ˢ privN1 F y H).filter fun pq => s(pq.1, pq.2) ∈ H

/-- Private triangle-witnesses for `e ∈ F` inside `W2set2 n \ suppVerts2 F`. -/
noncomputable def privTriWitnesses2 {n : ℕ} (F : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n))
    (H : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  (W2set2 n \ suppVerts2 F).filter fun w3 =>
    (∃ x y, s(x, y) = e ∧ w3 ∈ allTriWitnesses2 x y H) ∧
    (∀ e' ∈ F \ {e}, ∀ x' y', s(x', y') = e' → w3 ∉ allTriWitnesses2 x' y' H)

lemma allTriWitnesses2_symm {n : ℕ} (x y : Fin n) (H : Finset (Sym2 (Fin n))) :
    allTriWitnesses2 x y H = allTriWitnesses2 y x H := by
  ext w3
  simp only [allTriWitnesses2, triEdges2, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨w1, w2⟩, ⟨h1, h2, h12⟩, h1w, h2w⟩
    exact ⟨(w2, w1), ⟨h2, h1, by simpa [Sym2.eq_swap] using h12⟩, h2w, h1w⟩
  · rintro ⟨⟨w1, w2⟩, ⟨h1, h2, h12⟩, h1w, h2w⟩
    exact ⟨(w2, w1), ⟨h2, h1, by simpa [Sym2.eq_swap] using h12⟩, h2w, h1w⟩

lemma disjoint_privTriWitnesses2 {n : ℕ} (F : Finset (Sym2 (Fin n)))
    (H : Finset (Sym2 (Fin n))) {e1 e2 : Sym2 (Fin n)} (_he1 : e1 ∈ F) (he2 : e2 ∈ F) (hne : e1 ≠ e2) :
    Disjoint (privTriWitnesses2 F e1 H) (privTriWitnesses2 F e2 H) := by
  rw [Finset.disjoint_left]
  intro w3 h1 h2
  obtain ⟨_, ⟨x2, y2, hxy2, htri2⟩, _⟩ := Finset.mem_filter.mp h2
  have hforb := (Finset.mem_filter.mp h1).2.2 e2 (Finset.mem_sdiff.mpr ⟨he2, by simp [hne.symm]⟩) x2 y2 hxy2
  exact hforb htri2

/-- Sub-lemma 4a: lower tail for `|privN1 F z (edgeFinset n G)|`. -/
lemma prob_privN1_small_le {n : ℕ} (_hn : 16 ≤ n) (hα : (0 : ℝ) < (1 : ℝ) / 2)
    (F : Finset (Sym2 (Fin n))) (z : Fin n) (hz : z ∈ suppVerts2 F)
    (hVF_small : ((suppVerts2 F).card : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 1 / 4)
    (hW1_big : (1 : ℝ) / 3 * (n : ℝ) ≤ ((W1set2 n \ suppVerts2 F).card : ℝ)) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / 2) hα).real
      {G : SimpleGraph (Fin n) | ((privN1 F z (edgeFinset n G)).card : ℝ) ≤
        (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2)} ≤
      Real.exp (-(1 : ℝ) / 100 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / 2) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  have hp_eq : (p : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / 2)) := rfl
  set S := W1set2 n \ suppVerts2 F
  let U : Fin n → Finset (Sym2 (Fin n)) := fun w =>
    (suppVerts2 F).image (fun u => s(w, u))
  have hU_sub : ∀ w ∈ S, U w ⊆ allEdges n := by
    intro w hw a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    rw [mem_allEdges, Sym2.mk_isDiag_iff]
    intro heq; exact (Finset.mem_sdiff.mp hw).2 (heq ▸ hu)
  have hU_disj : (S : Set (Fin n)).PairwiseDisjoint U := by
    intro w1 hw1 w2 hw2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp ha1
    obtain ⟨u2, hu2, heq⟩ := Finset.mem_image.mp ha2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne h1.symm
    · exact (Finset.mem_sdiff.mp hw2).2 (h1 ▸ hu1)
  let P : Fin n → Finset (Sym2 (Fin n)) → Prop := fun w H => H = {s(w, z)}
  have hset_eq : {G : SimpleGraph (Fin n) | ((privN1 F z (edgeFinset n G)).card : ℝ) ≤
        (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2)} =
      {G : SimpleGraph (Fin n) | ((S.filter (fun w => P w (edgeFinset n G ∩ U w))).card : ℝ) ≤
        (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2)} := by
    ext G
    have hf : privN1 F z (edgeFinset n G) = S.filter (fun w => P w (edgeFinset n G ∩ U w)) := by
      ext w
      simp only [privN1, S, P, Finset.mem_filter]
      refine and_congr_right fun hw => ?_
      constructor
      · rintro ⟨hwz, hno⟩
        ext a; simp only [Finset.mem_inter, U, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨haG, u, hu, rfl⟩
          by_cases huz : u = z
          · subst huz; rfl
          · exact absurd haG (hno u (Finset.mem_sdiff.mpr ⟨hu, by simp [huz]⟩))
        · rintro rfl
          exact ⟨hwz, z, hz, rfl⟩
      · intro heq
        have hmem : s(w, z) ∈ edgeFinset n G ∩ U w := by rw [heq]; exact Finset.mem_singleton_self _
        refine ⟨(Finset.mem_inter.mp hmem).1, fun u hu haG => ?_⟩
        have huF := (Finset.mem_sdiff.mp hu).1
        have huz : u ≠ z := by simpa using (Finset.mem_sdiff.mp hu).2
        have hmem2 : s(w, u) ∈ edgeFinset n G ∩ U w :=
          Finset.mem_inter.mpr ⟨haG, Finset.mem_image_of_mem _ huF⟩
        rw [heq, Finset.mem_singleton, Sym2.eq_iff] at hmem2
        rcases hmem2 with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact huz rfl
        · exact (Finset.mem_sdiff.mp hw).2 (h1 ▸ hz)
    simp only [Set.mem_ofPred_eq, hf]
  rw [hset_eq]
  have hch := binomialRandom_real_chernoff_lower n p S U hU_sub hU_disj P
    ((1 : ℝ) / 2) ((1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2)) (by norm_num)
  refine hch.trans ?_
  have hPw : ∀ w ∈ S, (3 : ℝ) / 4 * (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤
      (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ U w)} := by
    intro w hw
    have hsub_t : ({s(w, z)} : Finset (Sym2 (Fin n))) ⊆ U w :=
      Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hz)
    have hcyl := binomialRandom_real_edge_cylinder n p (U w) {s(w, z)} (hU_sub w hw) hsub_t
    have hcard_U : (U w).card = (suppVerts2 F).card := by
      apply Finset.card_image_of_injOn
      intro u1 hu1 u2 hu2 heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd (h ▸ hu2) (Finset.mem_sdiff.mp hw).2
    have hcard_sdiff : (U w).card - 1 ≤ (suppVerts2 F).card := by omega
    have hpow_ge : (3 : ℝ) / 4 ≤ (1 - (p : ℝ)) ^ ((U w).card - 1) := by
      have h1 : 1 + (((U w).card - 1 : ℕ) : ℝ) * (-(p : ℝ)) ≤ (1 + (-(p : ℝ))) ^ ((U w).card - 1) :=
        one_add_mul_le_pow (by linarith [p.2.2] : (-2 : ℝ) ≤ -(p : ℝ)) ((U w).card - 1)
      rw [← sub_eq_add_neg] at h1
      have h2 : (((U w).card - 1 : ℕ) : ℝ) * (p : ℝ) ≤ 1 / 4 := by
        rw [hp_eq]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_sdiff)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans hVF_small
      linarith
    have hcyl' : (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ U w)} =
        (p : ℝ) * (1 - (p : ℝ)) ^ ((U w).card - 1) := by
      simpa [P, edgeFinset, Finset.card_singleton] using hcyl
    rw [hcyl', hp_eq, mul_comm ((3 : ℝ) / 4)]
    exact mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hμ_ge : (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
      ∑ w ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ U w)} := by
    have hmul : (n : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2)) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num : (1 : ℝ) + -((1 : ℝ) / 2) ≠ 0)]
      norm_num
    calc (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2)
      _ = ((1 : ℝ) / 3 * (n : ℝ)) * ((3 : ℝ) / 4 * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by
          rw [show ((1 : ℝ) / 3 * (n : ℝ)) * ((3 : ℝ) / 4 * (n : ℝ) ^ (-((1 : ℝ) / 2))) =
            (1 : ℝ) / 4 * ((n : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2))) by ring, hmul]
      _ ≤ (S.card : ℝ) * ((3 : ℝ) / 4 * (n : ℝ) ^ (-((1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_right hW1_big (by positivity)
      _ = ∑ _w ∈ S, (3 : ℝ) / 4 * (n : ℝ) ^ (-((1 : ℝ) / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ S, _ := Finset.sum_le_sum hPw
  apply Real.exp_le_exp.mpr
  have hexp_le : Real.exp (-((1 : ℝ) / 2)) ≤ (2 : ℝ) / 3 := by
    have h1 : (3 : ℝ) / 2 ≤ Real.exp ((1 : ℝ) / 2) := by linarith [Real.add_one_le_exp ((1 : ℝ) / 2)]
    rw [Real.exp_neg]
    calc (Real.exp ((1 : ℝ) / 2))⁻¹ ≤ ((3 : ℝ) / 2)⁻¹ :=
          inv_anti₀ (by norm_num) h1
      _ = (2 : ℝ) / 3 := by norm_num
  have h1 : (Real.exp (-((1 : ℝ) / 2)) - 1) *
      ∑ w ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ U w)} ≤
      (-(1 : ℝ) / 3) * ((1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
    have hnn : 0 ≤ (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    nlinarith
  have hsq_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  linarith

/-- Sub-lemma 4b: conditioned on `U_VF`, lower tail for `|privEdges1 F x y (edgeFinset n G)|`. -/
lemma prob_privEdges1_small_le {n : ℕ} (hn : 16 ≤ n) (hα : (0 : ℝ) < (1 : ℝ) / 2)
    (F : Finset (Sym2 (Fin n))) {x y : Fin n} (hxy : x ≠ y)
    (hx : x ∈ suppVerts2 F) (hy : y ∈ suppVerts2 F) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / 2) hα).real
      {G : SimpleGraph (Fin n) |
        (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privN1 F x (edgeFinset n G)).card : ℝ) ∧
        (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privN1 F y (edgeFinset n G)).card : ℝ) ∧
        ((privEdges1 F x y (edgeFinset n G)).card : ℝ) ≤ (1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2)} ≤
      Real.exp (-(1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / 2) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  have hp_eq : (p : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / 2)) := rfl
  set U_VF : Finset (Sym2 (Fin n)) := (allEdges n).filter fun a => ∃ z ∈ suppVerts2 F, z ∈ a
  set U_rest : Finset (Sym2 (Fin n)) := allEdges n \ U_VF
  have hUVF_sub : U_VF ⊆ allEdges n := Finset.filter_subset _ _
  have hUrest_sub : U_rest ⊆ allEdges n := Finset.sdiff_subset
  have hdisj : Disjoint U_VF U_rest := Finset.sdiff_disjoint.symm
  let A : Finset (Sym2 (Fin n)) → Prop := fun H =>
    (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privN1 F x H).card : ℝ) ∧
    (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privN1 F y H).card : ℝ)
  let B : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop := fun H1 H2 =>
    (((privN1 F x H1 ×ˢ privN1 F y H1).filter fun pq => s(pq.1, pq.2) ∈ H2).card : ℝ) ≤
      (1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2)
  have hsub_AB : {G : SimpleGraph (Fin n) |
        (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privN1 F x (edgeFinset n G)).card : ℝ) ∧
        (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privN1 F y (edgeFinset n G)).card : ℝ) ∧
        ((privEdges1 F x y (edgeFinset n G)).card : ℝ) ≤ (1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2)} ⊆
      {G : SimpleGraph (Fin n) | A (edgeFinset n G ∩ U_VF) ∧ B (edgeFinset n G ∩ U_VF) (edgeFinset n G ∩ U_rest)} := by
    intro G ⟨h1, h2, h3⟩
    have hpriv_eq : ∀ z ∈ suppVerts2 F, privN1 F z (edgeFinset n G ∩ U_VF) = privN1 F z (edgeFinset n G) := by
      intro z hz
      ext w; simp only [privN1, Finset.mem_filter]
      refine and_congr_right fun hw => ?_
      have hmem_UVF : ∀ u ∈ suppVerts2 F, s(w, u) ∈ U_VF := fun u hu => by
        refine Finset.mem_filter.mpr ⟨?_, u, hu, Sym2.mem_mk_right w u⟩
        rw [mem_allEdges, Sym2.mk_isDiag_iff]
        intro h; exact (Finset.mem_sdiff.mp hw).2 (h ▸ hu)
      refine and_congr ?_ (forall₂_congr fun u hu => not_congr ?_)
      · simp [Finset.mem_inter, hmem_UVF z hz]
      · simp [Finset.mem_inter, hmem_UVF u (Finset.mem_sdiff.mp hu).1]
    have hx_eq := hpriv_eq x hx
    have hy_eq := hpriv_eq y hy
    refine ⟨⟨by rw [hx_eq]; exact h1, by rw [hy_eq]; exact h2⟩, ?_⟩
    dsimp only [B]
    rw [hx_eq, hy_eq]
    have hfilt_eq : (privN1 F x (edgeFinset n G) ×ˢ privN1 F y (edgeFinset n G)).filter
          (fun pq => s(pq.1, pq.2) ∈ edgeFinset n G ∩ U_rest) =
        privEdges1 F x y (edgeFinset n G) := by
      ext ⟨w1, w2⟩
      simp only [privEdges1, Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
      refine and_congr_right fun ⟨hw1, hw2⟩ => ?_
      have hw1n : w1 ∉ suppVerts2 F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1).1).2
      have hw2n : w2 ∉ suppVerts2 F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2).1).2
      have hnot_UVF : s(w1, w2) ∉ U_VF := by
        intro hm
        obtain ⟨_, z, hz, hzm⟩ := Finset.mem_filter.mp hm
        rw [Sym2.mem_iff] at hzm
        rcases hzm with rfl | rfl
        · exact hw1n hz
        · exact hw2n hz
      exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_sdiff.mpr ⟨edgeFinset_subset_allEdges n G h, hnot_UVF⟩⟩⟩
    rw [hfilt_eq]; exact h3
  have hmono := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub_AB)
  rw [← measureReal_def, ← measureReal_def] at hmono
  refine hmono.trans ?_
  refine binomialRandom_real_cond_le n p U_VF U_rest hUVF_sub hUrest_sub hdisj A B
    (Real.exp (-(1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2))) (Real.exp_nonneg _) ?_
  intro H1 _ ⟨hNx_ge, hNy_ge⟩
  have hdisj_xy : Disjoint (privN1 F x H1) (privN1 F y H1) := by
    rw [Finset.disjoint_left]
    intro w hwx hwy
    have h1 := (Finset.mem_filter.mp hwx).2.2 y (Finset.mem_sdiff.mpr ⟨hy, by simp [hxy.symm]⟩)
    exact h1 (Finset.mem_filter.mp hwy).2.1
  set S := privN1 F x H1 ×ˢ privN1 F y H1
  have hU_sub : ∀ pq ∈ S, ({s(pq.1, pq.2)} : Finset (Sym2 (Fin n))) ⊆ allEdges n := by
    intro ⟨w1, w2⟩ hpq
    have ⟨hw1, hw2⟩ := Finset.mem_product.mp hpq
    rw [Finset.singleton_subset_iff, mem_allEdges, Sym2.mk_isDiag_iff]
    intro h; exact Finset.disjoint_left.mp hdisj_xy hw1 (h ▸ hw2)
  have hU_disj : (S : Set (Fin n × Fin n)).PairwiseDisjoint
      (fun pq => ({s(pq.1, pq.2)} : Finset (Sym2 (Fin n)))) := by
    intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hne
    rw [Function.onFun, Finset.disjoint_singleton]
    intro heq
    rw [Sym2.eq_iff] at heq
    have ⟨ha1, hb1⟩ := Finset.mem_product.mp h1
    have ⟨ha2, hb2⟩ := Finset.mem_product.mp h2
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact Finset.disjoint_left.mp hdisj_xy ha1 hb2
  have hset_eq : {G : SimpleGraph (Fin n) | B H1 (edgeFinset n G ∩ U_rest)} =
      {G : SimpleGraph (Fin n) | ((S.filter (fun pq => edgeFinset n G ∩ {s(pq.1, pq.2)} = {s(pq.1, pq.2)})).card : ℝ) ≤
        (1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2)} := by
    ext G
    have hf : S.filter (fun pq => s(pq.1, pq.2) ∈ edgeFinset n G ∩ U_rest) =
        S.filter (fun pq => edgeFinset n G ∩ {s(pq.1, pq.2)} = {s(pq.1, pq.2)}) := by
      ext ⟨w1, w2⟩
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.inter_eq_right, Finset.singleton_subset_iff]
      refine and_congr_right fun hpq => ?_
      have ⟨hw1, hw2⟩ := Finset.mem_product.mp hpq
      have hw1n : w1 ∉ suppVerts2 F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1).1).2
      have hw2n : w2 ∉ suppVerts2 F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2).1).2
      have hnot_UVF : s(w1, w2) ∉ U_VF := by
        intro hm
        obtain ⟨_, z, hz, hzm⟩ := Finset.mem_filter.mp hm
        rw [Sym2.mem_iff] at hzm
        rcases hzm with rfl | rfl
        · exact hw1n hz
        · exact hw2n hz
      exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_sdiff.mpr ⟨edgeFinset_subset_allEdges n G h, hnot_UVF⟩⟩⟩
    simp only [Set.mem_ofPred_eq, B, S, hf]
  rw [hset_eq]
  have hch := binomialRandom_real_chernoff_lower n p S (fun pq => {s(pq.1, pq.2)}) hU_sub hU_disj
    (fun pq H => H = {s(pq.1, pq.2)}) ((1 : ℝ) / 2) ((1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2)) (by norm_num)
  refine hch.trans ?_
  have hsum_eq : ∑ pq ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {s(pq.1, pq.2)} = {s(pq.1, pq.2)}} =
      (S.card : ℝ) * (p : ℝ) := by
    have ht : ∀ pq ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {s(pq.1, pq.2)} = {s(pq.1, pq.2)}} = (p : ℝ) := by
      intro pq hpq
      have hall := binomialRandom_real_all_edges n p {s(pq.1, pq.2)} (hU_sub pq hpq)
      have heq_s : {G : SimpleGraph (Fin n) | edgeFinset n G ∩ {s(pq.1, pq.2)} = {s(pq.1, pq.2)}} =
          {G : SimpleGraph (Fin n) | {s(pq.1, pq.2)} ⊆ edgeFinset n G} := by ext G; simp
      rw [heq_s, hall]; simp
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq]
  have hS_ge : (1 : ℝ) / 64 * (n : ℝ) ≤ (S.card : ℝ) := by
    have hcard : (S.card : ℝ) = ((privN1 F x H1).card : ℝ) * ((privN1 F y H1).card : ℝ) := by
      dsimp only [S]; rw [Finset.card_product, Nat.cast_mul]
    rw [hcard]
    have hsq : ((n : ℝ) ^ ((1 : ℝ) / 2)) * ((n : ℝ) ^ ((1 : ℝ) / 2)) = (n : ℝ) := by
      rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]; norm_num
    calc (1 : ℝ) / 64 * (n : ℝ)
      _ = ((1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2)) * ((1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
          rw [show ((1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2)) * ((1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2)) =
            (1 : ℝ) / 64 * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) by ring, hsq]
      _ ≤ _ := mul_le_mul hNx_ge hNy_ge (by positivity) (Nat.cast_nonneg _)
  have hμ_ge : (1 : ℝ) / 64 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (S.card : ℝ) * (p : ℝ) := by
    have hmul : (n : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2)) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num : (1 : ℝ) + -((1 : ℝ) / 2) ≠ 0)]
      norm_num
    rw [hp_eq]
    calc (1 : ℝ) / 64 * (n : ℝ) ^ ((1 : ℝ) / 2)
      _ = ((1 : ℝ) / 64 * (n : ℝ)) * (n : ℝ) ^ (-((1 : ℝ) / 2)) := by rw [mul_assoc, hmul]
      _ ≤ (S.card : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hS_ge (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  apply Real.exp_le_exp.mpr
  have hexp_le : Real.exp (-((1 : ℝ) / 2)) ≤ (2 : ℝ) / 3 := by
    have h1 : (3 : ℝ) / 2 ≤ Real.exp ((1 : ℝ) / 2) := by linarith [Real.add_one_le_exp ((1 : ℝ) / 2)]
    rw [Real.exp_neg]
    calc (Real.exp ((1 : ℝ) / 2))⁻¹ ≤ ((3 : ℝ) / 2)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = (2 : ℝ) / 3 := by norm_num
  have h1 : (Real.exp (-((1 : ℝ) / 2)) - 1) * ((S.card : ℝ) * (p : ℝ)) ≤
      (-(1 : ℝ) / 3) * ((1 : ℝ) / 64 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
    have hnn : 0 ≤ (1 : ℝ) / 64 * (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    nlinarith
  have hsq_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  linarith

/-- Symmetric union of `triEdges2 x' y' H` over all ordered endpoints `(x', y')` of `e'`. -/
def triEdgesSym2 {n : ℕ} (e' : Sym2 (Fin n)) (H : Finset (Sym2 (Fin n))) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun pq =>
    ∃ x' y' : Fin n, s(x', y') = e' ∧ pq ∈ triEdges2 x' y' H

set_option maxHeartbeats 800000 in
/-- Sub-lemma 4c: conditioned on the base edges touching `suppVerts2 F` and the outer graph,
if `GoodDegAll2`, `GoodCommon2`, `GoodXYEdges2`, and `|privEdges1 F x y| ≥ (1/128) n^{1/2}` hold,
then `|privTriWitnesses2 F s(x, y)| ≤ (1/2048) n^{1/2}` fails with probability
`≤ exp(-(1/20000) * n^{1/2})`. -/
lemma prob_privTri_cond_small_le {n : ℕ} (hn : 16384 ≤ n) (hα : (0 : ℝ) < (1 : ℝ) / 2)
    (F : Finset (Sym2 (Fin n))) (hF_edges : F ⊆ allEdges n)
    (x y : Fin n) (hxy : x ≠ y) (hmem : s(x, y) ∈ F)
    (hW2_big : (1 : ℝ) / 4 * (n : ℝ) ≤
      ((W2set2 n).card : ℝ) - ((suppVerts2 F).card : ℝ) * (1 + 2 * (n : ℝ) ^ ((1 : ℝ) / 2)))
    (h_err_small :
      (2 * (20 * Real.log (n : ℝ) + 4) + (1 : ℝ) / 64 +
        (F.card : ℝ) * (4 * (20 * Real.log (n : ℝ) + 4) + 72)) *
        (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 1 / 2) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / 2) hα).real
      {G : SimpleGraph (Fin n) |
        GoodDegAll2 n G ∧ GoodCommon2 n G ∧ GoodXYEdges2 n G ∧
        (1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privEdges1 F x y (edgeFinset n G)).card : ℝ) ∧
        ((privTriWitnesses2 F s(x, y) (edgeFinset n G)).card : ℝ) ≤
          (1 : ℝ) / 2048 * (n : ℝ) ^ ((1 : ℝ) / 2)} ≤
      Real.exp (-(1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / 2) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  have hp_eq : (p : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / 2)) := rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq_ge : (128 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h128 : (128 : ℝ) = ((16384 : ℝ)) ^ ((1 : ℝ) / 2) := by
      have : (16384 : ℝ) = (128 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h128]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num)
  have hx_mem : x ∈ suppVerts2 F := by
    simp only [suppVerts2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s(x, y), hmem, Sym2.mem_mk_left x y⟩
  have hy_mem : y ∈ suppVerts2 F := by
    simp only [suppVerts2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s(x, y), hmem, Sym2.mem_mk_right x y⟩
  set U_VF : Finset (Sym2 (Fin n)) := (allEdges n).filter fun a => ∃ z ∈ suppVerts2 F, z ∈ a
  have hUVF_sub : U_VF ⊆ allEdges n := Finset.filter_subset _ _
  let NVF : Finset (Sym2 (Fin n)) → Finset (Fin n) := fun Hbase =>
    suppVerts2 F ∪ Finset.univ.filter (fun w => ∃ z ∈ suppVerts2 F, s(w, z) ∈ Hbase)
  let W2p : Finset (Sym2 (Fin n)) → Finset (Fin n) := fun Hbase => W2set2 n \ NVF Hbase
  let Ucut : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) := fun Hbase =>
    (allEdges n \ U_VF).filter fun a => ∃ w3 ∈ W2p Hbase, ∃ u ∈ NVF Hbase, a = s(w3, u)
  have hUcut : ∀ Hbase ⊆ U_VF, Ucut Hbase ⊆ allEdges n \ U_VF := fun _ _ => Finset.filter_subset _ _
  let A : Finset (Sym2 (Fin n)) → Prop := fun Hout =>
    (∀ z ∈ suppVerts2 F, ((Finset.univ.filter fun w => s(z, w) ∈ Hout).card : ℝ) ≤
      2 * (n : ℝ) ^ ((1 : ℝ) / 2)) ∧
    (∀ u v : Fin n, u ≠ v →
      ((Finset.univ.filter fun w => s(u, w) ∈ Hout ∧ s(v, w) ∈ Hout).card : ℝ) ≤
        20 * Real.log (n : ℝ) + 4) ∧
    (∀ x' y' : Fin n, x' ≠ y' →
      ((triEdges2 x' y' Hout).card : ℝ) ≤ 36 * (n : ℝ) ^ ((1 : ℝ) / 2)) ∧
    (1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privEdges1 F x y Hout).card : ℝ)
  let B : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop := fun Hout Hcut =>
    (((W2p (Hout ∩ U_VF)).filter fun w3 =>
      (∃ pq ∈ privEdges1 F x y Hout, s(pq.1, w3) ∈ Hcut ∧ s(pq.2, w3) ∈ Hcut) ∧
      (∀ e' ∈ F \ {s(x, y)}, ∀ pq' ∈ triEdgesSym2 e' Hout,
        ¬ (s(pq'.1, w3) ∈ Hcut ∧ s(pq'.2, w3) ∈ Hcut))).card : ℝ) ≤
      (1 : ℝ) / 2048 * (n : ℝ) ^ ((1 : ℝ) / 2)
  have hsub : {G : SimpleGraph (Fin n) |
        GoodDegAll2 n G ∧ GoodCommon2 n G ∧ GoodXYEdges2 n G ∧
        (1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privEdges1 F x y (edgeFinset n G)).card : ℝ) ∧
        ((privTriWitnesses2 F s(x, y) (edgeFinset n G)).card : ℝ) ≤
          (1 : ℝ) / 2048 * (n : ℝ) ^ ((1 : ℝ) / 2)} ⊆
      {G : SimpleGraph (Fin n) |
        let Hbase := edgeFinset n G ∩ U_VF
        let Uout := allEdges n \ Ucut Hbase
        A (edgeFinset n G ∩ Uout) ∧ B (edgeFinset n G ∩ Uout) (edgeFinset n G ∩ Ucut Hbase)} := by
    intro G ⟨hDeg, hCom, hXYE, hPE, hPT⟩
    dsimp only [Set.mem_ofPred_eq]
    set Hbase := edgeFinset n G ∩ U_VF
    set Uout := allEdges n \ Ucut Hbase
    set Hout := edgeFinset n G ∩ Uout
    set Hcut := edgeFinset n G ∩ Ucut Hbase
    have hUVF_sub_out : U_VF ⊆ Uout := by
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨hUVF_sub ha, fun hm => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 ha⟩
    have hHout_inter : Hout ∩ U_VF = Hbase := by
      dsimp only [Hout, Hbase]
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hUVF_sub_out]
    have hHout_sub : Hout ⊆ edgeFinset n G := Finset.inter_subset_left
    have hmem_UVF_of : ∀ z ∈ suppVerts2 F, ∀ w : Fin n, s(w, z) ∈ edgeFinset n G → s(w, z) ∈ Hbase := by
      intro z hz w hwz
      refine Finset.mem_inter.mpr ⟨hwz, Finset.mem_filter.mpr ⟨edgeFinset_subset_allEdges n G hwz, z, hz, Sym2.mem_mk_right w z⟩⟩
    have hmem_NVF_of : ∀ z ∈ suppVerts2 F, ∀ w : Fin n, s(w, z) ∈ edgeFinset n G → w ∈ NVF Hbase := by
      intro z hz w hwz
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, hmem_UVF_of z hz w hwz⟩)
    have hnot_Ucut_of_NVF : ∀ u v : Fin n, u ∈ NVF Hbase → v ∈ NVF Hbase → s(u, v) ∉ Ucut Hbase := by
      intro u v hu hv hm
      obtain ⟨_, w3, hw3, u', _, heq⟩ := Finset.mem_filter.mp hm
      rw [Sym2.eq_iff] at heq
      have hw3n : w3 ∉ NVF Hbase := (Finset.mem_sdiff.mp hw3).2
      rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hw3n hu
      · exact hw3n hv
    have htri_eq : ∀ x' y' : Fin n, x' ∈ suppVerts2 F → y' ∈ suppVerts2 F →
        triEdges2 x' y' Hout = triEdges2 x' y' (edgeFinset n G) := by
      intro x' y' hx' hy'
      ext ⟨w1, w2⟩
      simp only [triEdges2, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2, h12⟩; exact ⟨hHout_sub h1, hHout_sub h2, hHout_sub h12⟩
      · rintro ⟨h1, h2, h12⟩
        have hw1 : w1 ∈ NVF Hbase := hmem_NVF_of x' hx' w1 h1
        have hw2 : w2 ∈ NVF Hbase := hmem_NVF_of y' hy' w2 h2
        refine ⟨Finset.mem_inter.mpr ⟨h1, hUVF_sub_out (Finset.mem_inter.mp (hmem_UVF_of x' hx' w1 h1)).2⟩,
          Finset.mem_inter.mpr ⟨h2, hUVF_sub_out (Finset.mem_inter.mp (hmem_UVF_of y' hy' w2 h2)).2⟩,
          Finset.mem_inter.mpr ⟨h12, Finset.mem_sdiff.mpr ⟨edgeFinset_subset_allEdges n G h12, hnot_Ucut_of_NVF w1 w2 hw1 hw2⟩⟩⟩
    have hprivN_eq : ∀ z ∈ suppVerts2 F, privN1 F z Hout = privN1 F z (edgeFinset n G) := by
      intro z hz
      ext w; simp only [privN1, Finset.mem_filter]
      refine and_congr_right fun hw => ?_
      have hmem_out : ∀ u ∈ suppVerts2 F, s(w, u) ∈ Hout ↔ s(w, u) ∈ edgeFinset n G := fun u hu =>
        ⟨fun h => hHout_sub h, fun h => Finset.mem_inter.mpr ⟨h, hUVF_sub_out (Finset.mem_inter.mp (hmem_UVF_of u hu w h)).2⟩⟩
      exact and_congr (hmem_out z hz) (forall₂_congr fun u hu => not_congr (hmem_out u (Finset.mem_sdiff.mp hu).1))
    have hprivE_eq : privEdges1 F x y Hout = privEdges1 F x y (edgeFinset n G) := by
      ext ⟨w1, w2⟩
      simp only [privEdges1, hprivN_eq x hx_mem, hprivN_eq y hy_mem, Finset.mem_filter, Finset.mem_product]
      refine and_congr_right fun ⟨hw1, hw2⟩ => ?_
      constructor
      · exact fun h => hHout_sub h
      · intro h12
        have h1 : w1 ∈ NVF Hbase := hmem_NVF_of x hx_mem w1 (Finset.mem_filter.mp hw1).2.1
        have h2 : w2 ∈ NVF Hbase := hmem_NVF_of y hy_mem w2 (Finset.mem_filter.mp hw2).2.1
        exact Finset.mem_inter.mpr ⟨h12, Finset.mem_sdiff.mpr ⟨edgeFinset_subset_allEdges n G h12, hnot_Ucut_of_NVF w1 w2 h1 h2⟩⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro z _
      have hsub_d : (Finset.univ.filter fun w => s(z, w) ∈ Hout) ⊆ Finset.univ.filter fun w => G.Adj z w := by
        intro w hw
        have hG := hHout_sub (Finset.mem_filter.mp hw).2
        rw [mem_edgeFinset] at hG
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub_d)).trans (hDeg z)
    · intro u v huv
      have hsub_c : (Finset.univ.filter fun w => s(u, w) ∈ Hout ∧ s(v, w) ∈ Hout) ⊆
          Finset.univ.filter fun w => G.Adj u w ∧ G.Adj v w := by
        intro w hw
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_edgeFinset.mp (hHout_sub h1),
          mem_edgeFinset.mp (hHout_sub h2)⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub_c)).trans (hCom u v huv)
    · intro x' y' hxy'
      have hsub_t : triEdges2 x' y' Hout ⊆ triEdges2 x' y' (edgeFinset n G) := by
        intro ⟨w1, w2⟩ hw
        obtain ⟨_, h1, h2, h12⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHout_sub h1, hHout_sub h2, hHout_sub h12⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub_t)).trans (hXYE x' y' hxy')
    · rw [hprivE_eq]; exact hPE
    · dsimp only [B]
      rw [hHout_inter]
      have hsub_w : (W2p Hbase).filter (fun w3 =>
            (∃ pq ∈ privEdges1 F x y Hout, s(pq.1, w3) ∈ Hcut ∧ s(pq.2, w3) ∈ Hcut) ∧
            (∀ e' ∈ F \ {s(x, y)}, ∀ pq' ∈ triEdgesSym2 e' Hout,
              ¬ (s(pq'.1, w3) ∈ Hcut ∧ s(pq'.2, w3) ∈ Hcut))) ⊆
          privTriWitnesses2 F s(x, y) (edgeFinset n G) := by
        intro w3 hw3
        obtain ⟨hw3_W2p, ⟨pq, hpq, h1c, h2c⟩, hno⟩ := Finset.mem_filter.mp hw3
        have hw3_W2 : w3 ∈ W2set2 n := (Finset.mem_sdiff.mp hw3_W2p).1
        have hw3_notNVF : w3 ∉ NVF Hbase := (Finset.mem_sdiff.mp hw3_W2p).2
        have hw3_notVF : w3 ∉ suppVerts2 F := fun hm => hw3_notNVF (Finset.mem_union_left _ hm)
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw3_W2, hw3_notVF⟩, ?_, ?_⟩
        · refine ⟨x, y, rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pq, ?_, (Finset.mem_inter.mp h1c).1, (Finset.mem_inter.mp h2c).1⟩⟩
          rw [hprivE_eq] at hpq
          obtain ⟨hprod, h12⟩ := Finset.mem_filter.mp hpq
          have ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp1).2.1, (Finset.mem_filter.mp hp2).2.1, h12⟩
        · intro e' he' x' y' hxy' htri'
          have he'F : e' ∈ F := (Finset.mem_sdiff.mp he').1
          have hx'F : x' ∈ suppVerts2 F := by
            simp only [suppVerts2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨e', he'F, hxy' ▸ Sym2.mem_mk_left x' y'⟩
          have hy'F : y' ∈ suppVerts2 F := by
            simp only [suppVerts2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨e', he'F, hxy' ▸ Sym2.mem_mk_right x' y'⟩
          obtain ⟨_, pq', hpq'G, h1G, h2G⟩ := Finset.mem_filter.mp htri'
          have hpq'out : pq' ∈ triEdges2 x' y' Hout := by rw [htri_eq x' y' hx'F hy'F]; exact hpq'G
          have hpq'sym : pq' ∈ triEdgesSym2 e' Hout :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, x', y', hxy', hpq'out⟩
          obtain ⟨_, h1x', h2y', _⟩ := Finset.mem_filter.mp hpq'G
          have h1NVF : pq'.1 ∈ NVF Hbase := hmem_NVF_of x' hx'F pq'.1 h1x'
          have h2NVF : pq'.2 ∈ NVF Hbase := hmem_NVF_of y' hy'F pq'.2 h2y'
          have h1notVF : s(pq'.1, w3) ∉ U_VF := by
            intro hm
            obtain ⟨_, z, hz, hzm⟩ := Finset.mem_filter.mp hm
            rw [Sym2.mem_iff] at hzm
            rcases hzm with rfl | rfl
            · exact hw3_notNVF (hmem_NVF_of pq'.1 hz w3 (by simpa [Sym2.eq_swap] using h1G))
            · exact hw3_notVF hz
          have h2notVF : s(pq'.2, w3) ∉ U_VF := by
            intro hm
            obtain ⟨_, z, hz, hzm⟩ := Finset.mem_filter.mp hm
            rw [Sym2.mem_iff] at hzm
            rcases hzm with rfl | rfl
            · exact hw3_notNVF (hmem_NVF_of pq'.2 hz w3 (by simpa [Sym2.eq_swap] using h2G))
            · exact hw3_notVF hz
          have h1cut : s(pq'.1, w3) ∈ Hcut :=
            Finset.mem_inter.mpr ⟨h1G, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨edgeFinset_subset_allEdges n G h1G, h1notVF⟩,
              w3, hw3_W2p, pq'.1, h1NVF, Sym2.eq_swap⟩⟩
          have h2cut : s(pq'.2, w3) ∈ Hcut :=
            Finset.mem_inter.mpr ⟨h2G, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨edgeFinset_subset_allEdges n G h2G, h2notVF⟩,
              w3, hw3_W2p, pq'.2, h2NVF, Sym2.eq_swap⟩⟩
          exact hno e' he' pq' hpq'sym ⟨h1cut, h2cut⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub_w)).trans hPT
  have hmono := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub)
  rw [← measureReal_def, ← measureReal_def] at hmono
  refine hmono.trans ?_
  refine binomialRandom_real_cond_dyn_le n p U_VF hUVF_sub Ucut hUcut A B
    (Real.exp (-(1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2))) (Real.exp_nonneg _) ?_
  intro Hbase hHb Hout hHout_sub_out hHout_base ⟨hDeg, hCom, hXYE, hPE⟩
  -- Pick a deterministic subset E0 ⊆ privEdges1 F x y Hout of exact size m0 = ⌈(1/128) n^{1/2}⌉
  set m0 : ℕ := Nat.ceil ((1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2))
  have hm0_le_card : m0 ≤ (privEdges1 F x y Hout).card := Nat.ceil_le.mpr hPE
  obtain ⟨E0, hE0_sub, hE0_card⟩ := Finset.exists_subset_card_eq hm0_le_card
  have hm0_ge : (1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (m0 : ℝ) := Nat.le_ceil _
  have hm0_le : (m0 : ℝ) ≤ (1 : ℝ) / 64 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : (m0 : ℝ) < (1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  -- Step 1: |W2p Hbase| ≥ (1/4) * n
  have hNVF_card : ((NVF Hbase).card : ℝ) ≤ ((suppVerts2 F).card : ℝ) * (1 + 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
    have hsub_u : Finset.univ.filter (fun w => ∃ z ∈ suppVerts2 F, s(w, z) ∈ Hbase) ⊆
        (suppVerts2 F).biUnion (fun z => Finset.univ.filter (fun w => s(z, w) ∈ Hout)) := by
      intro w hw
      obtain ⟨_, z, hz, hwz⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [← hHout_base] at hwz
      simpa [Sym2.eq_swap] using (Finset.mem_inter.mp hwz).1
    have h1 : ((NVF Hbase).card : ℝ) ≤ ((suppVerts2 F).card : ℝ) +
        ((suppVerts2 F).biUnion (fun z => Finset.univ.filter (fun w => s(z, w) ∈ Hout))).card := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_le_card hsub_u) _)
    have h2 : (((suppVerts2 F).biUnion (fun z => Finset.univ.filter (fun w => s(z, w) ∈ Hout))).card : ℝ) ≤
        ((suppVerts2 F).card : ℝ) * (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
      calc (((suppVerts2 F).biUnion (fun z => Finset.univ.filter (fun w => s(z, w) ∈ Hout))).card : ℝ)
        _ ≤ ∑ z ∈ suppVerts2 F, ((Finset.univ.filter (fun w => s(z, w) ∈ Hout)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ suppVerts2 F, (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) := Finset.sum_le_sum fun z hz => hDeg z hz
        _ = ((suppVerts2 F).card : ℝ) * (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hW2p_ge : (1 : ℝ) / 4 * (n : ℝ) ≤ ((W2p Hbase).card : ℝ) := by
    have h1 : ((W2set2 n).card : ℝ) - ((NVF Hbase).card : ℝ) ≤ ((W2p Hbase).card : ℝ) := by
      have hnat : (W2set2 n).card ≤ (W2p Hbase).card + (NVF Hbase).card := by
        calc (W2set2 n).card ≤ (W2p Hbase ∪ NVF Hbase).card := Finset.card_le_card (by intro w hw; by_cases h : w ∈ NVF Hbase <;> simp [W2p, hw, h])
          _ ≤ (W2p Hbase).card + (NVF Hbase).card := Finset.card_union_le _ _
      have : ((W2set2 n).card : ℝ) ≤ ((W2p Hbase).card : ℝ) + ((NVF Hbase).card : ℝ) := by exact_mod_cast hnat
      linarith
    linarith
  -- Step 2: Set up independent stars U(w3) for w3 ∈ W2p Hbase
  set N_inner : Finset (Fin n) := NVF Hbase \ suppVerts2 F
  let U : Fin n → Finset (Sym2 (Fin n)) := fun w3 => N_inner.image (fun u => s(w3, u))
  have hU_sub_Ucut : ∀ w3 ∈ W2p Hbase, U w3 ⊆ Ucut Hbase := by
    intro w3 hw3 a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    have hu_NVF : u ∈ NVF Hbase := (Finset.mem_sdiff.mp hu).1
    have hu_notVF : u ∉ suppVerts2 F := (Finset.mem_sdiff.mp hu).2
    have hw3_notNVF : w3 ∉ NVF Hbase := (Finset.mem_sdiff.mp hw3).2
    have hw3_notVF : w3 ∉ suppVerts2 F := fun hm => hw3_notNVF (Finset.mem_union_left _ hm)
    have hne : w3 ≠ u := fun h => hw3_notNVF (h ▸ hu_NVF)
    have hall : s(w3, u) ∈ allEdges n := by rw [mem_allEdges, Sym2.mk_isDiag_iff]; exact hne
    have hnotVF : s(w3, u) ∉ U_VF := by
      intro hm
      obtain ⟨_, z, hz, hzm⟩ := Finset.mem_filter.mp hm
      rw [Sym2.mem_iff] at hzm
      rcases hzm with rfl | rfl
      · exact hw3_notVF hz
      · exact hu_notVF hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hall, hnotVF⟩, w3, hw3, u, hu_NVF, rfl⟩
  have hU_sub : ∀ w3 ∈ W2p Hbase, U w3 ⊆ allEdges n := fun w3 hw3 =>
    (hU_sub_Ucut w3 hw3).trans ((hUcut Hbase hHb).trans Finset.sdiff_subset)
  have hU_disj : (W2p Hbase : Set (Fin n)).PairwiseDisjoint U := by
    intro w1 hw1 w2 hw2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp ha1
    obtain ⟨u2, hu2, heq⟩ := Finset.mem_image.mp ha2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne h1.symm
    · exact (Finset.mem_sdiff.mp hw2).2 (h1 ▸ (Finset.mem_sdiff.mp hu1).1)
  let P : Fin n → Finset (Sym2 (Fin n)) → Prop := fun w3 H =>
    (∃ pq ∈ E0, s(pq.1, w3) ∈ H ∧ s(pq.2, w3) ∈ H) ∧
    (∀ e' ∈ F \ {s(x, y)}, ∀ pq' ∈ triEdgesSym2 e' Hout,
      ¬ (s(pq'.1, w3) ∈ H ∧ s(pq'.2, w3) ∈ H))
  -- Replacing privEdges1 by E0 and Hcut by (edgeFinset n G ∩ U w3) only shrinks the count, so B is a subset of the Chernoff event
  have hsub_ch : {G : SimpleGraph (Fin n) | B Hout (edgeFinset n G ∩ Ucut Hbase)} ⊆
      {G : SimpleGraph (Fin n) | (((W2p Hbase).filter (fun w3 => P w3 (edgeFinset n G ∩ U w3))).card : ℝ) ≤
        (1 : ℝ) / 2048 * (n : ℝ) ^ ((1 : ℝ) / 2)} := by
    intro G hG
    dsimp only [Set.mem_ofPred_eq, B] at hG ⊢
    rw [hHout_base] at hG
    have hfilt_sub : (W2p Hbase).filter (fun w3 => P w3 (edgeFinset n G ∩ U w3)) ⊆
        (W2p Hbase).filter (fun w3 =>
          (∃ pq ∈ privEdges1 F x y Hout, s(pq.1, w3) ∈ edgeFinset n G ∩ Ucut Hbase ∧ s(pq.2, w3) ∈ edgeFinset n G ∩ Ucut Hbase) ∧
          (∀ e' ∈ F \ {s(x, y)}, ∀ pq' ∈ triEdgesSym2 e' Hout,
            ¬ (s(pq'.1, w3) ∈ edgeFinset n G ∩ Ucut Hbase ∧ s(pq'.2, w3) ∈ edgeFinset n G ∩ Ucut Hbase))) := by
      intro w3 hw3
      obtain ⟨hw3_mem, ⟨pq, hpq, h1, h2⟩, hno⟩ := Finset.mem_filter.mp hw3
      refine Finset.mem_filter.mpr ⟨hw3_mem, ?_, ?_⟩
      · exact ⟨pq, hE0_sub hpq,
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1, hU_sub_Ucut w3 hw3_mem (Finset.mem_inter.mp h1).2⟩,
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h2).1, hU_sub_Ucut w3 hw3_mem (Finset.mem_inter.mp h2).2⟩⟩
      · intro e' he' pq' hpq' ⟨h1c, h2c⟩
        -- Both s(pq'.1, w3) and s(pq'.2, w3) are in Ucut Hbase, so pq'.1, pq'.2 ∈ N_inner, hence in U w3!
        have hmem_U : ∀ u : Fin n, s(u, w3) ∈ Ucut Hbase → s(u, w3) ∈ U w3 := by
          intro u hu
          obtain ⟨hu_sdiff, w3', hw3', u', hu', heq⟩ := Finset.mem_filter.mp hu
          have hu_notVF : s(u, w3) ∉ U_VF := (Finset.mem_sdiff.mp hu_sdiff).2
          have hu_mem_N : u ∈ NVF Hbase := by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd hu' (Finset.mem_sdiff.mp hw3_mem).2
            · exact hu'
          have hu_nVF : u ∉ suppVerts2 F := by
            intro hm
            exact hu_notVF (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu_sdiff).1, u, hm, Sym2.mem_mk_left u w3⟩)
          exact Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu_mem_N, hu_nVF⟩, Sym2.eq_swap⟩
        exact hno e' he' pq' hpq'
          ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1c).1, hmem_U pq'.1 (Finset.mem_inter.mp h1c).2⟩,
           Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h2c).1, hmem_U pq'.2 (Finset.mem_inter.mp h2c).2⟩⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hfilt_sub)).trans hG
  have hmono_ch := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub_ch)
  rw [← measureReal_def, ← measureReal_def] at hmono_ch
  refine hmono_ch.trans ?_
  have hch := binomialRandom_real_chernoff_lower n p (W2p Hbase) U hU_sub hU_disj P
    ((1 : ℝ) / 2) ((1 : ℝ) / 2048 * (n : ℝ) ^ ((1 : ℝ) / 2)) (by norm_num)
  refine hch.trans ?_
  -- Step 3: Bonferroni lower bound for each w3 ∈ W2p Hbase
  have hP_ge : ∀ w3 ∈ W2p Hbase,
      (1 : ℝ) / 256 * (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | P w3 (edgeFinset n G ∩ U w3)} := by
    intro w3 hw3
    have hw3_notNVF : w3 ∉ NVF Hbase := (Finset.mem_sdiff.mp hw3).2
    have hE0_in_Ninner : ∀ pq ∈ E0, pq.1 ∈ N_inner ∧ pq.2 ∈ N_inner ∧ pq.1 ≠ pq.2 := by
      intro pq hpq
      have hpq' := hE0_sub hpq
      obtain ⟨hprod, h12⟩ := Finset.mem_filter.mp hpq'
      have ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
      have h1x : s(pq.1, x) ∈ Hout := (Finset.mem_filter.mp hp1).2.1
      have h2y : s(pq.2, y) ∈ Hout := (Finset.mem_filter.mp hp2).2.1
      have h1n : pq.1 ∉ suppVerts2 F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp1).1).2
      have h2n : pq.2 ∉ suppVerts2 F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp2).1).2
      have h1b : s(pq.1, x) ∈ Hbase := by
        rw [← hHout_base]
        exact Finset.mem_inter.mpr ⟨h1x, Finset.mem_filter.mpr ⟨(hHout_sub_out.trans Finset.sdiff_subset) h1x, x, hx_mem, Sym2.mem_mk_right _ _⟩⟩
      have h2b : s(pq.2, y) ∈ Hbase := by
        rw [← hHout_base]
        exact Finset.mem_inter.mpr ⟨h2y, Finset.mem_filter.mpr ⟨(hHout_sub_out.trans Finset.sdiff_subset) h2y, y, hy_mem, Sym2.mem_mk_right _ _⟩⟩
      have h1ne2 : pq.1 ≠ pq.2 := by
        have hdiag := mem_allEdges.mp ((hHout_sub_out.trans Finset.sdiff_subset) h12)
        rwa [Sym2.mk_isDiag_iff] at hdiag
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx_mem, h1b⟩), h1n⟩,
             Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy_mem, h2b⟩), h2n⟩,
             h1ne2⟩
    let Ev : (Fin n × Fin n) → Set (SimpleGraph (Fin n)) := fun pq =>
      {G : SimpleGraph (Fin n) | s(pq.1, w3) ∈ edgeFinset n G ∩ U w3 ∧ s(pq.2, w3) ∈ edgeFinset n G ∩ U w3}
    let Bset : Set (SimpleGraph (Fin n)) :=
      ⋃ e' ∈ F \ {s(x, y)}, ⋃ pq' ∈ triEdgesSym2 e' Hout, Ev pq'
    let D : (Fin n × Fin n) → Set (SimpleGraph (Fin n)) := fun pq =>
      Ev pq \ ((⋃ pq2 ∈ E0.erase pq, Ev pq2) ∪ Bset)
    have hD_disj : (E0 : Set (Fin n × Fin n)).PairwiseDisjoint D := by
      intro pq1 h1 pq2 h2 hne
      rw [Function.onFun, Set.disjoint_left]
      intro G hG1 hG2
      exact hG1.2 (Or.inl (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne.symm, h2⟩) hG2.1))
    have hD_sub : (⋃ pq ∈ E0, D pq) ⊆ {G : SimpleGraph (Fin n) | P w3 (edgeFinset n G ∩ U w3)} := by
      intro G hG
      obtain ⟨pq, hpq, hG1, hG2⟩ := Set.mem_iUnion₂.mp hG
      refine ⟨⟨pq, hpq, hG1⟩, fun e' he' pq' hpq' hbad => ?_⟩
      exact hG2 (Or.inr (Set.mem_biUnion he' (Set.mem_biUnion hpq' hbad)))
    have hsum_le : ∑ pq ∈ E0, (SimpleGraph.binomialRandom (Fin n) p).real (D pq) ≤
        (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | P w3 (edgeFinset n G ∩ U w3)} := by
      have h1 := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hD_sub)
      rw [measure_biUnion_finset hD_disj (fun _ _ => Prob.measurableSet_of_fin n _),
        ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at h1
      exact h1
    -- Helper: measure of Ev pq1 ∩ Ev pq2 is ≤ p^(card of distinct endpoints)
    have hpair_prob : ∀ u1 u2 v1 v2 : Fin n,
        (SimpleGraph.binomialRandom (Fin n) p).real (Ev (u1, u2) ∩ Ev (v1, v2)) ≤
        (p : ℝ) ^ (({u1, u2, v1, v2} : Finset (Fin n)).card) := by
      intro u1 u2 v1 v2
      by_cases hall : u1 ∈ N_inner ∧ u2 ∈ N_inner ∧ v1 ∈ N_inner ∧ v2 ∈ N_inner
      · obtain ⟨hu1, hu2, hv1, hv2⟩ := hall
        let E4 : Finset (Sym2 (Fin n)) := ({u1, u2, v1, v2} : Finset (Fin n)).image (fun u => s(u, w3))
        have hE4_sub : E4 ⊆ allEdges n := by
          intro a ha
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
          have huN : u ∈ NVF Hbase := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact (Finset.mem_sdiff.mp hu1).1
            · exact (Finset.mem_sdiff.mp hu2).1
            · exact (Finset.mem_sdiff.mp hv1).1
            · exact (Finset.mem_sdiff.mp hv2).1
          rw [mem_allEdges, Sym2.mk_isDiag_iff]
          intro heq; exact hw3_notNVF (heq ▸ huN)
        have hE4_card : E4.card = ({u1, u2, v1, v2} : Finset (Fin n)).card := by
          refine Finset.card_image_of_injOn ?_
          intro a _ b _ hab
          rw [Sym2.eq_iff] at hab
          rcases hab with ⟨h, _⟩ | ⟨h1, h2⟩
          · exact h
          · exact h1.trans h2
        have hsub4 : Ev (u1, u2) ∩ Ev (v1, v2) ⊆ {G : SimpleGraph (Fin n) | E4 ⊆ edgeFinset n G} := by
          intro G ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ a ha
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact (Finset.mem_inter.mp h1).1
          · exact (Finset.mem_inter.mp h2).1
          · exact (Finset.mem_inter.mp h3).1
          · exact (Finset.mem_inter.mp h4).1
        have hm := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub4)
        rw [← measureReal_def, ← measureReal_def, binomialRandom_real_all_edges n p E4 hE4_sub, hE4_card] at hm
        exact hm
      · have hempty : Ev (u1, u2) ∩ Ev (v1, v2) = ∅ := by
          ext G; simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          have hmem_in : ∀ u, s(u, w3) ∈ U w3 → u ∈ N_inner := by
            intro u hu
            obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hu
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact absurd (h2 ▸ (Finset.mem_sdiff.mp hu').1) hw3_notNVF
            · exact h2 ▸ hu'
          exact hall ⟨hmem_in u1 (Finset.mem_inter.mp h1).2, hmem_in u2 (Finset.mem_inter.mp h2).2,
            hmem_in v1 (Finset.mem_inter.mp h3).2, hmem_in v2 (Finset.mem_inter.mp h4).2⟩
        rw [hempty, measureReal_empty]
        exact pow_nonneg p.2.1 _
    -- Lower bound μ.real (D pq) for each pq ∈ E0
    have hD_ge : ∀ pq ∈ E0,
        (1 : ℝ) / 2 * (n : ℝ) ^ (-1 : ℝ) ≤ (SimpleGraph.binomialRandom (Fin n) p).real (D pq) := by
      intro pq hpq
      obtain ⟨hp1_N, hp2_N, hp12_ne⟩ := hE0_in_Ninner pq hpq
      -- Exact measure of Ev pq = p^2 = n^{-1}
      have hEv_eq : (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq) = (n : ℝ) ^ (-1 : ℝ) := by
        let E2 : Finset (Sym2 (Fin n)) := {s(pq.1, w3), s(pq.2, w3)}
        have hE2_sub : E2 ⊆ allEdges n := by
          intro a ha
          simp only [E2, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · rw [mem_allEdges, Sym2.mk_isDiag_iff]; intro h; exact hw3_notNVF (h ▸ (Finset.mem_sdiff.mp hp1_N).1)
          · rw [mem_allEdges, Sym2.mk_isDiag_iff]; intro h; exact hw3_notNVF (h ▸ (Finset.mem_sdiff.mp hp2_N).1)
        have hE2_card : E2.card = 2 := by
          rw [Finset.card_pair]
          intro heq; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h1, _⟩
          · exact hp12_ne h
          · exact hw3_notNVF (h1 ▸ (Finset.mem_sdiff.mp hp1_N).1)
        have hEv_set : Ev pq = {G : SimpleGraph (Fin n) | E2 ⊆ edgeFinset n G} := by
          ext G
          have h1U : s(pq.1, w3) ∈ U w3 := Finset.mem_image.mpr ⟨pq.1, hp1_N, Sym2.eq_swap⟩
          have h2U : s(pq.2, w3) ∈ U w3 := Finset.mem_image.mpr ⟨pq.2, hp2_N, Sym2.eq_swap⟩
          simp only [Ev, E2, Set.mem_ofPred_eq, Finset.mem_inter, h1U, h2U, and_true,
            Finset.insert_subset_iff, Finset.singleton_subset_iff]
        rw [hEv_set, binomialRandom_real_all_edges n p E2 hE2_sub, hE2_card, hp_eq,
          ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        norm_num
      -- Subadditivity: μ(Ev pq) ≤ μ(D pq) + ∑_{pq2 ∈ E0.erase pq} μ(Ev pq ∩ Ev pq2) + ∑_{e' ∈ F\{s(x,y)}} ∑_{pq'} μ(Ev pq ∩ Ev pq')
      have hcov : Ev pq ⊆ D pq ∪ (⋃ pq2 ∈ E0.erase pq, Ev pq ∩ Ev pq2) ∪
          (⋃ e' ∈ F \ {s(x, y)}, ⋃ pq' ∈ triEdgesSym2 e' Hout, Ev pq ∩ Ev pq') := by
        intro G hG
        by_cases hD : G ∈ D pq
        · exact Or.inl (Or.inl hD)
        · have hnot : G ∈ (⋃ pq2 ∈ E0.erase pq, Ev pq2) ∪ Bset := by
            by_contra hc; exact hD ⟨hG, hc⟩
          rcases hnot with h1 | h2
          · obtain ⟨pq2, hpq2, hG2⟩ := Set.mem_iUnion₂.mp h1
            exact Or.inl (Or.inr (Set.mem_biUnion hpq2 ⟨hG, hG2⟩))
          · obtain ⟨e', he', hrest⟩ := Set.mem_iUnion₂.mp h2
            obtain ⟨pq', hpq', hG'⟩ := Set.mem_iUnion₂.mp hrest
            exact Or.inr (Set.mem_biUnion he' (Set.mem_biUnion hpq' ⟨hG, hG'⟩))
      have hsub_sum : (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq) ≤
          (SimpleGraph.binomialRandom (Fin n) p).real (D pq) +
          ∑ pq2 ∈ E0.erase pq, (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq2) +
          ∑ e' ∈ F \ {s(x, y)}, ∑ pq' ∈ triEdgesSym2 e' Hout,
            (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq') := by
        have h1 := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hcov)
        rw [← measureReal_def, ← measureReal_def] at h1
        have h2 := measureReal_union_le p (D pq ∪ ⋃ pq2 ∈ E0.erase pq, Ev pq ∩ Ev pq2)
          (⋃ e' ∈ F \ {s(x, y)}, ⋃ pq' ∈ triEdgesSym2 e' Hout, Ev pq ∩ Ev pq')
        have h3 := measureReal_union_le p (D pq) (⋃ pq2 ∈ E0.erase pq, Ev pq ∩ Ev pq2)
        have h4 : (SimpleGraph.binomialRandom (Fin n) p).real (⋃ pq2 ∈ E0.erase pq, Ev pq ∩ Ev pq2) ≤
            ∑ pq2 ∈ E0.erase pq, (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq2) := by
          have := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _)
            (measure_biUnion_finset_le (E0.erase pq) (fun pq2 => Ev pq ∩ Ev pq2))
          rwa [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at this
        have h5 : (SimpleGraph.binomialRandom (Fin n) p).real
              (⋃ e' ∈ F \ {s(x, y)}, ⋃ pq' ∈ triEdgesSym2 e' Hout, Ev pq ∩ Ev pq') ≤
            ∑ e' ∈ F \ {s(x, y)}, ∑ pq' ∈ triEdgesSym2 e' Hout,
              (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq') := by
          have ha := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _)
            (measure_biUnion_finset_le (F \ {s(x, y)}) (fun e' => ⋃ pq' ∈ triEdgesSym2 e' Hout, Ev pq ∩ Ev pq'))
          rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at ha
          refine ha.trans (Finset.sum_le_sum fun e' _ => ?_)
          have hb := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _)
            (measure_biUnion_finset_le (triEdgesSym2 e' Hout) (fun pq' => Ev pq ∩ Ev pq'))
          rwa [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hb
        linarith
      -- Helper powers of p
      have hp3 : (p : ℝ) ^ 3 = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
        rw [hp_eq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_add hn_pos]
        norm_num
      have hp4 : (p : ℝ) ^ 4 = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-1 : ℝ) := by
        rw [hp_eq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_add hn_pos]
        norm_num
      -- Bound Term 1: ∑ pq2 ∈ E0.erase pq, μ(Ev pq ∩ Ev pq2)
      have hterm1 : ∑ pq2 ∈ E0.erase pq, (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq2) ≤
          (n : ℝ) ^ (-1 : ℝ) * ((2 * (20 * Real.log (n : ℝ) + 4) + (1 : ℝ) / 64) * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by
        let S_sh := (E0.erase pq).filter (fun pq2 => pq2.1 = pq.1 ∨ pq2.2 = pq.2)
        let S_dj := (E0.erase pq).filter (fun pq2 => ¬ (pq2.1 = pq.1 ∨ pq2.2 = pq.2))
        have hsplit := (Finset.sum_filter_add_sum_filter_not (E0.erase pq)
          (fun pq2 => pq2.1 = pq.1 ∨ pq2.2 = pq.2)
          (fun pq2 => (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq2))).symm
        rw [hsplit]
        have hsh_le : ∑ pq2 ∈ S_sh, (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq2) ≤
            (S_sh.card : ℝ) * (p : ℝ) ^ 3 := by
          calc ∑ pq2 ∈ S_sh, (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq2)
            _ ≤ ∑ _pq2 ∈ S_sh, (p : ℝ) ^ 3 := by
                refine Finset.sum_le_sum fun pq2 hpq2 => ?_
                have hmem_er := (Finset.mem_filter.mp hpq2).1
                have hne_pq : pq2 ≠ pq := (Finset.mem_erase.mp hmem_er).1
                have h3le : 3 ≤ ({pq.1, pq.2, pq2.1, pq2.2} : Finset (Fin n)).card := by
                  have hsh := (Finset.mem_filter.mp hpq2).2
                  have hdisj_xy : Disjoint (privN1 F x Hout) (privN1 F y Hout) := by
                    rw [Finset.disjoint_left]; intro w hwx hwy
                    exact (Finset.mem_filter.mp hwx).2.2 y (Finset.mem_sdiff.mpr ⟨hy_mem, by simp [hxy.symm]⟩) (Finset.mem_filter.mp hwy).2.1
                  have hpq_pr := Finset.mem_product.mp (Finset.mem_filter.mp (hE0_sub hpq)).1
                  have hpq2_pr := Finset.mem_product.mp (Finset.mem_filter.mp (hE0_sub (Finset.mem_erase.mp hmem_er).2)).1
                  rcases hsh with h1 | h2
                  · have h2ne : pq2.2 ≠ pq.2 := fun h => hne_pq (Prod.ext h1 h)
                    have hsub3 : ({pq.1, pq.2, pq2.2} : Finset (Fin n)) ⊆ {pq.1, pq.2, pq2.1, pq2.2} := by
                      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
                    have hc3 : ({pq.1, pq.2, pq2.2} : Finset (Fin n)).card = 3 := by
                      rw [Finset.card_insert_of_notMem, Finset.card_pair h2ne.symm]
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨hp12_ne, fun h => Finset.disjoint_left.mp hdisj_xy hpq_pr.1 (h ▸ hpq2_pr.2)⟩
                    exact hc3 ▸ Finset.card_le_card hsub3
                  · have h1ne : pq2.1 ≠ pq.1 := fun h => hne_pq (Prod.ext h h2)
                    have hsub3 : ({pq.1, pq.2, pq2.1} : Finset (Fin n)) ⊆ {pq.1, pq.2, pq2.1, pq2.2} := by
                      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
                    have hc3 : ({pq.1, pq.2, pq2.1} : Finset (Fin n)).card = 3 := by
                      rw [Finset.card_insert_of_notMem, Finset.card_pair]
                      · intro h; exact Finset.disjoint_left.mp hdisj_xy hpq2_pr.1 (h ▸ hpq_pr.2)
                      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                        exact ⟨hp12_ne, h1ne.symm⟩
                    exact hc3 ▸ Finset.card_le_card hsub3
                exact (hpair_prob pq.1 pq.2 pq2.1 pq2.2).trans (pow_le_pow_of_le_one p.2.1 p.2.2 h3le)
            _ = (S_sh.card : ℝ) * (p : ℝ) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
        have hSsh_card : (S_sh.card : ℝ) ≤ 2 * (20 * Real.log (n : ℝ) + 4) := by
          have hsub_u : S_sh ⊆ ((Finset.univ.filter (fun w => s(pq.1, w) ∈ Hout ∧ s(y, w) ∈ Hout)).image (fun w => (pq.1, w))) ∪
              ((Finset.univ.filter (fun w => s(pq.2, w) ∈ Hout ∧ s(x, w) ∈ Hout)).image (fun w => (w, pq.2))) := by
            intro pq2 hpq2
            have hmemE := hE0_sub (Finset.mem_erase.mp (Finset.mem_filter.mp hpq2).1).2
            have h12 := (Finset.mem_filter.mp hmemE).2
            have ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hmemE).1
            rcases (Finset.mem_filter.mp hpq2).2 with h1 | h2
            · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨pq2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Prod.ext h1.symm rfl⟩)
              · rw [← h1]; exact h12
              · simpa [Sym2.eq_swap] using (Finset.mem_filter.mp hp2).2.1
            · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨pq2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Prod.ext rfl h2.symm⟩)
              · rw [← h2]; simpa [Sym2.eq_swap] using h12
              · simpa [Sym2.eq_swap] using (Finset.mem_filter.mp hp1).2.1
          have hne1 : pq.1 ≠ y := fun h => (Finset.mem_sdiff.mp hp1_N).2 (h ▸ hy_mem)
          have hne2 : pq.2 ≠ x := fun h => (Finset.mem_sdiff.mp hp2_N).2 (h ▸ hx_mem)
          have hc_le : (S_sh.card : ℝ) ≤
              ((Finset.univ.filter (fun w => s(pq.1, w) ∈ Hout ∧ s(y, w) ∈ Hout)).card : ℝ) +
              ((Finset.univ.filter (fun w => s(pq.2, w) ∈ Hout ∧ s(x, w) ∈ Hout)).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub_u).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
          linarith [hCom pq.1 y hne1, hCom pq.2 x hne2]
        have hdj_le : ∑ pq2 ∈ S_dj, (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq2) ≤
            (m0 : ℝ) * (p : ℝ) ^ 4 := by
          have hSdj_card : S_dj.card ≤ m0 := by
            rw [← hE0_card]
            exact Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
          calc ∑ pq2 ∈ S_dj, (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq2)
            _ ≤ ∑ _pq2 ∈ S_dj, (p : ℝ) ^ 4 := by
                refine Finset.sum_le_sum fun pq2 hpq2 => ?_
                have hmem_er := (Finset.mem_filter.mp hpq2).1
                have hnotsh := (Finset.mem_filter.mp hpq2).2
                push Not at hnotsh
                have hdisj_xy : Disjoint (privN1 F x Hout) (privN1 F y Hout) := by
                  rw [Finset.disjoint_left]; intro w hwx hwy
                  exact (Finset.mem_filter.mp hwx).2.2 y (Finset.mem_sdiff.mpr ⟨hy_mem, by simp [hxy.symm]⟩) (Finset.mem_filter.mp hwy).2.1
                have hpq_pr := Finset.mem_product.mp (Finset.mem_filter.mp (hE0_sub hpq)).1
                have hpq2_pr := Finset.mem_product.mp (Finset.mem_filter.mp (hE0_sub (Finset.mem_erase.mp hmem_er).2)).1
                have h4eq : ({pq.1, pq.2, pq2.1, pq2.2} : Finset (Fin n)).card = 4 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
                  · intro h; exact Finset.disjoint_left.mp hdisj_xy hpq2_pr.1 (h ▸ hpq2_pr.2)
                  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun h => Finset.disjoint_left.mp hdisj_xy hpq2_pr.1 (h ▸ hpq_pr.2), hnotsh.2.symm⟩
                  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨hp12_ne, hnotsh.1.symm, fun h => Finset.disjoint_left.mp hdisj_xy hpq_pr.1 (h ▸ hpq2_pr.2)⟩
                exact (hpair_prob pq.1 pq.2 pq2.1 pq2.2).trans (by rw [h4eq])
            _ = (S_dj.card : ℝ) * (p : ℝ) ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (m0 : ℝ) * (p : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSdj_card) (pow_nonneg p.2.1 _)
        have hm0p4 : (m0 : ℝ) * (p : ℝ) ^ 4 ≤ (n : ℝ) ^ (-1 : ℝ) * ((1 : ℝ) / 64 * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by
          rw [hp4]
          have hmul : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-1 : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          calc (m0 : ℝ) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-1 : ℝ))
            _ ≤ ((1 : ℝ) / 64 * (n : ℝ) ^ ((1 : ℝ) / 2)) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) :=
                mul_le_mul_of_nonneg_right hm0_le (by positivity)
            _ = (n : ℝ) ^ (-1 : ℝ) * ((1 : ℝ) / 64 * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-1 : ℝ))) := by ring
            _ = (n : ℝ) ^ (-1 : ℝ) * ((1 : ℝ) / 64 * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by rw [hmul]
        have h1_bound : (S_sh.card : ℝ) * (p : ℝ) ^ 3 ≤
            (n : ℝ) ^ (-1 : ℝ) * (2 * (20 * Real.log (n : ℝ) + 4) * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by
          rw [hp3]
          calc (S_sh.card : ℝ) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2)))
            _ ≤ (2 * (20 * Real.log (n : ℝ) + 4)) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2))) :=
                mul_le_mul_of_nonneg_right hSsh_card (by positivity)
            _ = (n : ℝ) ^ (-1 : ℝ) * (2 * (20 * Real.log (n : ℝ) + 4) * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by ring
        linarith
      -- Bound Term 2: ∑ e' ∈ F \ {s(x, y)}, ∑ pq' ∈ triEdgesSym2 e' Hout, μ(Ev pq ∩ Ev pq')
      have hterm2 : ∑ e' ∈ F \ {s(x, y)}, ∑ pq' ∈ triEdgesSym2 e' Hout,
            (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq') ≤
          (n : ℝ) ^ (-1 : ℝ) * ((F.card : ℝ) * (4 * (20 * Real.log (n : ℝ) + 4) + 72) * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by
        have he'_bound : ∀ e' ∈ F \ {s(x, y)},
            ∑ pq' ∈ triEdgesSym2 e' Hout, (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq') ≤
            (n : ℝ) ^ (-1 : ℝ) * ((4 * (20 * Real.log (n : ℝ) + 4) + 72) * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by
          intro e' he'
          have he'F : e' ∈ F := (Finset.mem_sdiff.mp he').1
          have he'ne : e' ≠ s(x, y) := by simpa using (Finset.mem_sdiff.mp he').2
          induction e' using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := by
              have := mem_allEdges.mp (hF_edges he'F)
              rwa [Sym2.mk_isDiag_iff] at this
            have haF : a ∈ suppVerts2 F := by
              simp only [suppVerts2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨s(a, b), he'F, Sym2.mem_mk_left a b⟩
            have hbF : b ∈ suppVerts2 F := by
              simp only [suppVerts2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨s(a, b), he'F, Sym2.mem_mk_right a b⟩
            have hsym_card : ((triEdgesSym2 s(a, b) Hout).card : ℝ) ≤ 72 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
              have hsub_ab : triEdgesSym2 s(a, b) Hout ⊆ triEdges2 a b Hout ∪ triEdges2 b a Hout := by
                intro pq' hpq'
                obtain ⟨_, x', y', hxy', hmem'⟩ := Finset.mem_filter.mp hpq'
                rw [Sym2.eq_iff] at hxy'
                rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Finset.mem_union_left _ hmem'
                · exact Finset.mem_union_right _ hmem'
              have hc : ((triEdgesSym2 s(a, b) Hout).card : ℝ) ≤
                  ((triEdges2 a b Hout).card : ℝ) + ((triEdges2 b a Hout).card : ℝ) := by
                exact_mod_cast (Finset.card_le_card hsub_ab).trans (Finset.card_union_le _ _)
              linarith [hXYE a b hab, hXYE b a hab.symm]
            let T_sh := (triEdgesSym2 s(a, b) Hout).filter (fun pq' =>
              pq'.1 = pq.1 ∨ pq'.1 = pq.2 ∨ pq'.2 = pq.1 ∨ pq'.2 = pq.2)
            let T_dj := (triEdgesSym2 s(a, b) Hout).filter (fun pq' =>
              ¬ (pq'.1 = pq.1 ∨ pq'.1 = pq.2 ∨ pq'.2 = pq.1 ∨ pq'.2 = pq.2))
            have hsplit := (Finset.sum_filter_add_sum_filter_not (triEdgesSym2 s(a, b) Hout)
              (fun pq' => pq'.1 = pq.1 ∨ pq'.1 = pq.2 ∨ pq'.2 = pq.1 ∨ pq'.2 = pq.2)
              (fun pq' => (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq'))).symm
            rw [hsplit]
            -- Helper: for any pq' ∈ triEdgesSym2 s(a, b) Hout, {pq'.1, pq'.2} ≠ {pq.1, pq.2}
            have hnot_same : ∀ pq' ∈ triEdgesSym2 s(a, b) Hout,
                ¬ ((pq'.1 = pq.1 ∧ pq'.2 = pq.2) ∨ (pq'.1 = pq.2 ∧ pq'.2 = pq.1)) := by
              intro pq' hpq' hsame
              obtain ⟨_, x', y', hxy', hmem'⟩ := Finset.mem_filter.mp hpq'
              obtain ⟨_, h1x', h2y', _⟩ := Finset.mem_filter.mp hmem'
              have ⟨hp1_f, hp2_f⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (hE0_sub hpq)).1
              have hx'F : x' ∈ suppVerts2 F := by
                rw [Sym2.eq_iff] at hxy'; rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
              have hy'F : y' ∈ suppVerts2 F := by
                rw [Sym2.eq_iff] at hxy'; rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
              rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1] at h1x'; rw [h2] at h2y'
                have hx'eq : x' = x := by
                  by_contra hne
                  exact (Finset.mem_filter.mp hp1_f).2.2 x' (Finset.mem_sdiff.mpr ⟨hx'F, by simp [hne]⟩) h1x'
                have hy'eq : y' = y := by
                  by_contra hne
                  exact (Finset.mem_filter.mp hp2_f).2.2 y' (Finset.mem_sdiff.mpr ⟨hy'F, by simp [hne]⟩) h2y'
                exact he'ne (by rw [← hxy', hx'eq, hy'eq])
              · rw [h1] at h1x'; rw [h2] at h2y'
                have hx'eq : x' = y := by
                  by_contra hne
                  exact (Finset.mem_filter.mp hp2_f).2.2 x' (Finset.mem_sdiff.mpr ⟨hx'F, by simp [hne]⟩) h1x'
                have hy'eq : y' = x := by
                  by_contra hne
                  exact (Finset.mem_filter.mp hp1_f).2.2 y' (Finset.mem_sdiff.mpr ⟨hy'F, by simp [hne]⟩) h2y'
                exact he'ne (by rw [← hxy', hx'eq, hy'eq, Sym2.eq_swap])
            have hTsh_le : ∑ pq' ∈ T_sh, (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq') ≤
                (T_sh.card : ℝ) * (p : ℝ) ^ 3 := by
              calc ∑ pq' ∈ T_sh, (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq')
                _ ≤ ∑ _pq' ∈ T_sh, (p : ℝ) ^ 3 := by
                    refine Finset.sum_le_sum fun pq' hpq' => ?_
                    have hmem_s := (Finset.mem_filter.mp hpq').1
                    have hsh := (Finset.mem_filter.mp hpq').2
                    have hns := hnot_same pq' hmem_s
                    have hpq'_ne : pq'.1 ≠ pq'.2 := by
                      obtain ⟨_, _, _, _, hm'⟩ := Finset.mem_filter.mp hmem_s
                      have h12 := (Finset.mem_filter.mp hm').2.2.2
                      have hd := mem_allEdges.mp ((hHout_sub_out.trans Finset.sdiff_subset) h12)
                      rwa [Sym2.mk_isDiag_iff] at hd
                    have h3le : 3 ≤ ({pq.1, pq.2, pq'.1, pq'.2} : Finset (Fin n)).card := by
                      rcases hsh with h1 | h2 | h3 | h4
                      · have hne2 : pq'.2 ≠ pq.2 := fun h => hns (Or.inl ⟨h1, h⟩)
                        have hne1 : pq'.2 ≠ pq.1 := h1 ▸ hpq'_ne.symm
                        have hsub3 : ({pq.1, pq.2, pq'.2} : Finset (Fin n)) ⊆ {pq.1, pq.2, pq'.1, pq'.2} := by
                          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
                        have hc3 : ({pq.1, pq.2, pq'.2} : Finset (Fin n)).card = 3 := by
                          rw [Finset.card_insert_of_notMem, Finset.card_pair hne2.symm]
                          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                          exact ⟨hp12_ne, hne1.symm⟩
                        exact hc3 ▸ Finset.card_le_card hsub3
                      · have hne1 : pq'.2 ≠ pq.1 := fun h => hns (Or.inr ⟨h2, h⟩)
                        have hne2 : pq'.2 ≠ pq.2 := h2 ▸ hpq'_ne.symm
                        have hsub3 : ({pq.1, pq.2, pq'.2} : Finset (Fin n)) ⊆ {pq.1, pq.2, pq'.1, pq'.2} := by
                          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
                        have hc3 : ({pq.1, pq.2, pq'.2} : Finset (Fin n)).card = 3 := by
                          rw [Finset.card_insert_of_notMem, Finset.card_pair hne2.symm]
                          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                          exact ⟨hp12_ne, hne1.symm⟩
                        exact hc3 ▸ Finset.card_le_card hsub3
                      · have hne2 : pq'.1 ≠ pq.2 := fun h => hns (Or.inr ⟨h, h3⟩)
                        have hne1 : pq'.1 ≠ pq.1 := h3 ▸ hpq'_ne
                        have hsub3 : ({pq.1, pq.2, pq'.1} : Finset (Fin n)) ⊆ {pq.1, pq.2, pq'.1, pq'.2} := by
                          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
                        have hc3 : ({pq.1, pq.2, pq'.1} : Finset (Fin n)).card = 3 := by
                          rw [Finset.card_insert_of_notMem, Finset.card_pair hne2.symm]
                          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                          exact ⟨hp12_ne, hne1.symm⟩
                        exact hc3 ▸ Finset.card_le_card hsub3
                      · have hne1 : pq'.1 ≠ pq.1 := fun h => hns (Or.inl ⟨h, h4⟩)
                        have hne2 : pq'.1 ≠ pq.2 := h4 ▸ hpq'_ne
                        have hsub3 : ({pq.1, pq.2, pq'.1} : Finset (Fin n)) ⊆ {pq.1, pq.2, pq'.1, pq'.2} := by
                          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
                        have hc3 : ({pq.1, pq.2, pq'.1} : Finset (Fin n)).card = 3 := by
                          rw [Finset.card_insert_of_notMem, Finset.card_pair hne2.symm]
                          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                          exact ⟨hp12_ne, hne1.symm⟩
                        exact hc3 ▸ Finset.card_le_card hsub3
                    exact (hpair_prob pq.1 pq.2 pq'.1 pq'.2).trans (pow_le_pow_of_le_one p.2.1 p.2.2 h3le)
                _ = (T_sh.card : ℝ) * (p : ℝ) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
            have hTsh_card : (T_sh.card : ℝ) ≤ 4 * (20 * Real.log (n : ℝ) + 4) := by
              -- Every pq' ∈ T_sh has one coord in {pq.1, pq.2} and the other is a common neighbor of that coord and either a or b!
              -- Wait: if pq'.1 = pq.1, then pq'.1 ~ x' ∈ {a, b} fixes x' = x (so the other endpoint y' ∈ {a, b} is uniquely determined!).
              -- Even simpler: if pq'.1 = pq.1, then pq'.1 ~ x' forces x' = x, so y' ∈ {a, b} \ {x} has AT MOST 1 element!
              -- Let's just use the 4 cases explicitly with {a, b}: each of (pq.1, b), (pq.1, a), (pq.2, b), (pq.2, a) — wait,
              -- for pq'.1 = pq.1: x' = x, so if a = x then y' = b, and if b = x then y' = a (if neither, impossible!).
              -- So in ALL cases, for a fixed u ∈ {pq.1, pq.2}, the other endpoint y' is uniquely determined by {a, b} and u!
              let otherV : Fin n → Fin n := fun z => if z = a then b else a
              have hsub_4 : T_sh ⊆
                  ((Finset.univ.filter (fun w => s(pq.1, w) ∈ Hout ∧ s(otherV x, w) ∈ Hout)).image (fun w => (pq.1, w))) ∪
                  ((Finset.univ.filter (fun w => s(pq.2, w) ∈ Hout ∧ s(otherV y, w) ∈ Hout)).image (fun w => (pq.2, w))) ∪
                  ((Finset.univ.filter (fun w => s(pq.1, w) ∈ Hout ∧ s(otherV x, w) ∈ Hout)).image (fun w => (w, pq.1))) ∪
                  ((Finset.univ.filter (fun w => s(pq.2, w) ∈ Hout ∧ s(otherV y, w) ∈ Hout)).image (fun w => (w, pq.2))) := by
                intro pq' hpq'
                obtain ⟨hmem_s, hsh⟩ := Finset.mem_filter.mp hpq'
                obtain ⟨_, x', y', hxy', hmem'⟩ := Finset.mem_filter.mp hmem_s
                obtain ⟨_, h1x', h2y', h12'⟩ := Finset.mem_filter.mp hmem'
                have ⟨hp1_f, hp2_f⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (hE0_sub hpq)).1
                have hx'F : x' ∈ suppVerts2 F := by
                  rw [Sym2.eq_iff] at hxy'; rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
                have hy'F : y' ∈ suppVerts2 F := by
                  rw [Sym2.eq_iff] at hxy'; rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
                have hother : ∀ u v : Fin n, s(u, v) = s(a, b) → v = otherV u := by
                  intro u v huv
                  rw [Sym2.eq_iff] at huv
                  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · simp [otherV]
                  · simp [otherV, hab.symm]
                rcases hsh with h1 | h2 | h3 | h4
                · rw [h1] at h1x'
                  have hx'eq : x' = x := by
                    by_contra hne
                    exact (Finset.mem_filter.mp hp1_f).2.2 x' (Finset.mem_sdiff.mpr ⟨hx'F, by simp [hne]⟩) h1x'
                  have hy'eq : y' = otherV x := hother x' y' hxy' |> fun h => by rw [← hx'eq]; exact h
                  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
                  refine Finset.mem_image.mpr ⟨pq'.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Prod.ext h1.symm rfl⟩
                  · rw [← h1]; exact h12'
                  · rw [← hy'eq]; simpa [Sym2.eq_swap] using h2y'
                · rw [h2] at h1x'
                  have hx'eq : x' = y := by
                    by_contra hne
                    exact (Finset.mem_filter.mp hp2_f).2.2 x' (Finset.mem_sdiff.mpr ⟨hx'F, by simp [hne]⟩) h1x'
                  have hy'eq : y' = otherV y := hother x' y' hxy' |> fun h => by rw [← hx'eq]; exact h
                  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
                  refine Finset.mem_image.mpr ⟨pq'.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Prod.ext h2.symm rfl⟩
                  · rw [← h2]; exact h12'
                  · rw [← hy'eq]; simpa [Sym2.eq_swap] using h2y'
                · rw [h3] at h2y'
                  have hy'eq : y' = x := by
                    by_contra hne
                    exact (Finset.mem_filter.mp hp1_f).2.2 y' (Finset.mem_sdiff.mpr ⟨hy'F, by simp [hne]⟩) h2y'
                  have hx'eq : x' = otherV x := hother y' x' (by simpa [Sym2.eq_swap] using hxy') |> fun h => by rw [← hy'eq]; exact h
                  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
                  refine Finset.mem_image.mpr ⟨pq'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Prod.ext rfl h3.symm⟩
                  · rw [← h3]; simpa [Sym2.eq_swap] using h12'
                  · rw [← hx'eq]; simpa [Sym2.eq_swap] using h1x'
                · rw [h4] at h2y'
                  have hy'eq : y' = y := by
                    by_contra hne
                    exact (Finset.mem_filter.mp hp2_f).2.2 y' (Finset.mem_sdiff.mpr ⟨hy'F, by simp [hne]⟩) h2y'
                  have hx'eq : x' = otherV y := hother y' x' (by simpa [Sym2.eq_swap] using hxy') |> fun h => by rw [← hy'eq]; exact h
                  refine Finset.mem_union_right _ ?_
                  refine Finset.mem_image.mpr ⟨pq'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Prod.ext rfl h4.symm⟩
                  · rw [← h4]; simpa [Sym2.eq_swap] using h12'
                  · rw [← hx'eq]; simpa [Sym2.eq_swap] using h1x'
              have hoxF : otherV x ∈ suppVerts2 F := by dsimp only [otherV]; split_ifs <;> assumption
              have hoyF : otherV y ∈ suppVerts2 F := by dsimp only [otherV]; split_ifs <;> assumption
              have hne1 : pq.1 ≠ otherV x := fun h => (Finset.mem_sdiff.mp hp1_N).2 (h ▸ hoxF)
              have hne2 : pq.2 ≠ otherV y := fun h => (Finset.mem_sdiff.mp hp2_N).2 (h ▸ hoyF)
              have hc4 : (T_sh.card : ℝ) ≤
                  ((Finset.univ.filter (fun w => s(pq.1, w) ∈ Hout ∧ s(otherV x, w) ∈ Hout)).card : ℝ) +
                  ((Finset.univ.filter (fun w => s(pq.2, w) ∈ Hout ∧ s(otherV y, w) ∈ Hout)).card : ℝ) +
                  ((Finset.univ.filter (fun w => s(pq.1, w) ∈ Hout ∧ s(otherV x, w) ∈ Hout)).card : ℝ) +
                  ((Finset.univ.filter (fun w => s(pq.2, w) ∈ Hout ∧ s(otherV y, w) ∈ Hout)).card : ℝ) := by
                have hn12 : T_sh.card ≤
                    (Finset.univ.filter (fun w => s(pq.1, w) ∈ Hout ∧ s(otherV x, w) ∈ Hout)).card +
                    (Finset.univ.filter (fun w => s(pq.2, w) ∈ Hout ∧ s(otherV y, w) ∈ Hout)).card +
                    (Finset.univ.filter (fun w => s(pq.1, w) ∈ Hout ∧ s(otherV x, w) ∈ Hout)).card +
                    (Finset.univ.filter (fun w => s(pq.2, w) ∈ Hout ∧ s(otherV y, w) ∈ Hout)).card :=
                  (Finset.card_le_card hsub_4).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
                    ((Finset.card_union_le _ _).trans (Nat.add_le_add
                      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
                      Finset.card_image_le))
                    Finset.card_image_le))
                exact_mod_cast hn12
              linarith [hCom pq.1 (otherV x) hne1, hCom pq.2 (otherV y) hne2]
            have hTdj_le : ∑ pq' ∈ T_dj, (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq') ≤
                (72 * (n : ℝ) ^ ((1 : ℝ) / 2)) * (p : ℝ) ^ 4 := by
              have hTdj_card : (T_dj.card : ℝ) ≤ 72 * (n : ℝ) ^ ((1 : ℝ) / 2) :=
                (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hsym_card
              calc ∑ pq' ∈ T_dj, (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq')
                _ ≤ ∑ _pq' ∈ T_dj, (p : ℝ) ^ 4 := by
                    refine Finset.sum_le_sum fun pq' hpq' => ?_
                    have hmem_s := (Finset.mem_filter.mp hpq').1
                    have hnotsh := (Finset.mem_filter.mp hpq').2
                    push Not at hnotsh
                    have hpq'_ne : pq'.1 ≠ pq'.2 := by
                      obtain ⟨_, _, _, _, hm'⟩ := Finset.mem_filter.mp hmem_s
                      have h12 := (Finset.mem_filter.mp hm').2.2.2
                      have hd := mem_allEdges.mp ((hHout_sub_out.trans Finset.sdiff_subset) h12)
                      rwa [Sym2.mk_isDiag_iff] at hd
                    have h4eq : ({pq.1, pq.2, pq'.1, pq'.2} : Finset (Fin n)).card = 4 := by
                      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hpq'_ne]
                      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                        exact ⟨hnotsh.2.1.symm, hnotsh.2.2.2.symm⟩
                      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                        exact ⟨hp12_ne, hnotsh.1.symm, hnotsh.2.2.1.symm⟩
                    exact (hpair_prob pq.1 pq.2 pq'.1 pq'.2).trans (by rw [h4eq])
                _ = (T_dj.card : ℝ) * (p : ℝ) ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (72 * (n : ℝ) ^ ((1 : ℝ) / 2)) * (p : ℝ) ^ 4 :=
                    mul_le_mul_of_nonneg_right hTdj_card (pow_nonneg p.2.1 _)
            have hTsh_b : (T_sh.card : ℝ) * (p : ℝ) ^ 3 ≤
                (n : ℝ) ^ (-1 : ℝ) * (4 * (20 * Real.log (n : ℝ) + 4) * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by
              rw [hp3]
              calc (T_sh.card : ℝ) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2)))
                _ ≤ (4 * (20 * Real.log (n : ℝ) + 4)) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2))) :=
                    mul_le_mul_of_nonneg_right hTsh_card (by positivity)
                _ = (n : ℝ) ^ (-1 : ℝ) * (4 * (20 * Real.log (n : ℝ) + 4) * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by ring
            have hTdj_b : (72 * (n : ℝ) ^ ((1 : ℝ) / 2)) * (p : ℝ) ^ 4 =
                (n : ℝ) ^ (-1 : ℝ) * (72 * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by
              rw [hp4]
              have hmul : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-1 : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
                rw [← Real.rpow_add hn_pos]; norm_num
              calc (72 * (n : ℝ) ^ ((1 : ℝ) / 2)) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-1 : ℝ))
                _ = (n : ℝ) ^ (-1 : ℝ) * (72 * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-1 : ℝ))) := by ring
                _ = (n : ℝ) ^ (-1 : ℝ) * (72 * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by rw [hmul]
            linarith
        calc ∑ e' ∈ F \ {s(x, y)}, ∑ pq' ∈ triEdgesSym2 e' Hout,
              (SimpleGraph.binomialRandom (Fin n) p).real (Ev pq ∩ Ev pq')
          _ ≤ ∑ _e' ∈ F \ {s(x, y)},
                (n : ℝ) ^ (-1 : ℝ) * ((4 * (20 * Real.log (n : ℝ) + 4) + 72) * (n : ℝ) ^ (-((1 : ℝ) / 2))) :=
              Finset.sum_le_sum he'_bound
          _ = ((F \ {s(x, y)}).card : ℝ) *
                ((n : ℝ) ^ (-1 : ℝ) * ((4 * (20 * Real.log (n : ℝ) + 4) + 72) * (n : ℝ) ^ (-((1 : ℝ) / 2)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (F.card : ℝ) *
                ((n : ℝ) ^ (-1 : ℝ) * ((4 * (20 * Real.log (n : ℝ) + 4) + 72) * (n : ℝ) ^ (-((1 : ℝ) / 2)))) := by
              have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) (by positivity)
          _ = (n : ℝ) ^ (-1 : ℝ) * ((F.card : ℝ) * (4 * (20 * Real.log (n : ℝ) + 4) + 72) * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by ring
      have htot_err : (n : ℝ) ^ (-1 : ℝ) * ((2 * (20 * Real.log (n : ℝ) + 4) + (1 : ℝ) / 64) * (n : ℝ) ^ (-((1 : ℝ) / 2))) +
          (n : ℝ) ^ (-1 : ℝ) * ((F.card : ℝ) * (4 * (20 * Real.log (n : ℝ) + 4) + 72) * (n : ℝ) ^ (-((1 : ℝ) / 2))) ≤
          (1 : ℝ) / 2 * (n : ℝ) ^ (-1 : ℝ) := by
        have heq : (n : ℝ) ^ (-1 : ℝ) * ((2 * (20 * Real.log (n : ℝ) + 4) + (1 : ℝ) / 64) * (n : ℝ) ^ (-((1 : ℝ) / 2))) +
            (n : ℝ) ^ (-1 : ℝ) * ((F.card : ℝ) * (4 * (20 * Real.log (n : ℝ) + 4) + 72) * (n : ℝ) ^ (-((1 : ℝ) / 2))) =
            (n : ℝ) ^ (-1 : ℝ) * ((2 * (20 * Real.log (n : ℝ) + 4) + (1 : ℝ) / 64 +
              (F.card : ℝ) * (4 * (20 * Real.log (n : ℝ) + 4) + 72)) * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by ring
        rw [heq]
        calc (n : ℝ) ^ (-1 : ℝ) * _ ≤ (n : ℝ) ^ (-1 : ℝ) * (1 / 2) :=
              mul_le_mul_of_nonneg_left h_err_small (by positivity)
          _ = (1 : ℝ) / 2 * (n : ℝ) ^ (-1 : ℝ) := by ring
      linarith
    have hsum_ge : (1 : ℝ) / 256 * (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤
        ∑ pq ∈ E0, (SimpleGraph.binomialRandom (Fin n) p).real (D pq) := by
      have hmul : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-1 : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc (1 : ℝ) / 256 * (n : ℝ) ^ (-((1 : ℝ) / 2))
        _ = ((1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2)) * ((1 : ℝ) / 2 * (n : ℝ) ^ (-1 : ℝ)) := by
            rw [show ((1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2)) * ((1 : ℝ) / 2 * (n : ℝ) ^ (-1 : ℝ)) =
              (1 : ℝ) / 256 * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-1 : ℝ)) by ring, hmul]
        _ ≤ (m0 : ℝ) * ((1 : ℝ) / 2 * (n : ℝ) ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_right hm0_ge (by positivity)
        _ = ∑ _pq ∈ E0, ((1 : ℝ) / 2 * (n : ℝ) ^ (-1 : ℝ)) := by rw [Finset.sum_const, hE0_card, nsmul_eq_mul]
        _ ≤ ∑ pq ∈ E0, (SimpleGraph.binomialRandom (Fin n) p).real (D pq) := Finset.sum_le_sum hD_ge
    exact hsum_ge.trans hsum_le
  -- Step 4: Conclude Chernoff exponent bound
  have hμ_ge : (1 : ℝ) / 1024 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
      ∑ w3 ∈ W2p Hbase, (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | P w3 (edgeFinset n G ∩ U w3)} := by
    have hmul : (n : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2)) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num : (1 : ℝ) + -((1 : ℝ) / 2) ≠ 0)]
      norm_num
    calc (1 : ℝ) / 1024 * (n : ℝ) ^ ((1 : ℝ) / 2)
      _ = ((1 : ℝ) / 4 * (n : ℝ)) * ((1 : ℝ) / 256 * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by
          rw [show ((1 : ℝ) / 4 * (n : ℝ)) * ((1 : ℝ) / 256 * (n : ℝ) ^ (-((1 : ℝ) / 2))) =
            (1 : ℝ) / 1024 * ((n : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2))) by ring, hmul]
      _ ≤ ((W2p Hbase).card : ℝ) * ((1 : ℝ) / 256 * (n : ℝ) ^ (-((1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_right hW2p_ge (by positivity)
      _ = ∑ _w3 ∈ W2p Hbase, ((1 : ℝ) / 256 * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hP_ge
  apply Real.exp_le_exp.mpr
  have hexp_le : Real.exp (-((1 : ℝ) / 2)) ≤ (2 : ℝ) / 3 := by
    have h1 : (3 : ℝ) / 2 ≤ Real.exp ((1 : ℝ) / 2) := by linarith [Real.add_one_le_exp ((1 : ℝ) / 2)]
    rw [Real.exp_neg]
    calc (Real.exp ((1 : ℝ) / 2))⁻¹ ≤ ((3 : ℝ) / 2)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = (2 : ℝ) / 3 := by norm_num
  have h1 : (Real.exp (-((1 : ℝ) / 2)) - 1) *
      (∑ w3 ∈ W2p Hbase, (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | P w3 (edgeFinset n G ∩ U w3)}) ≤
      (-(1 : ℝ) / 3) * ((1 : ℝ) / 1024 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
    have hnn : 0 ≤ (1 : ℝ) / 1024 * (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    nlinarith
  have hsq_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  linarith

/-! ### Part 5: Dynamic-cut `IsoV(F)` pair-realization bound and `UnivPairs` union bound -/

/-- All triangle-witnesses `w3` for an unordered pair `e` in edge set `H`. -/
def allTriWitnessesSym2 {n : ℕ} (e : Sym2 (Fin n)) (H : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun w3 => ∃ x y : Fin n, s(x, y) = e ∧ w3 ∈ allTriWitnesses2 x y H

lemma allTriWitnessesSym2_eq {n : ℕ} (x y : Fin n) (H : Finset (Sym2 (Fin n))) :
    allTriWitnessesSym2 s(x, y) H = allTriWitnesses2 x y H := by
  ext w3
  simp only [allTriWitnessesSym2, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x', y', hxy, hw⟩
    rw [Sym2.eq_iff] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hw
    · rwa [allTriWitnesses2_symm] at hw
  · intro hw; exact ⟨x, y, rfl, hw⟩

set_option maxHeartbeats 800000 in
/-- Conditional failure probability for realizing `(F, f)` via `IsoV(F)`. -/
lemma prob_pair_cond_fail_two_le {n : ℕ} (hn : 16 ≤ n) (hα : (0 : ℝ) < (1 : ℝ) / 2)
    (F : Finset (Sym2 (Fin n))) (hF_edges : F ⊆ allEdges n)
    (f : Sym2 (Fin n) → Bool)
    (hIso_big : (1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
      (mV2 n : ℝ) / 2 - ((suppVerts2 F).card : ℝ) * (4 * Real.log (n : ℝ) + 5)) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / 2) hα).real
      {G : SimpleGraph (Fin n) |
        GoodIsoV2 n G ∧ GoodDegV2 n G ∧ GoodXYTri2 n G ∧
        (∀ e ∈ F, (1 : ℝ) / 2048 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
          ((privTriWitnesses2 F e (edgeFinset n G)).card : ℝ)) ∧
        ¬ ∃ v : Fin n, ∀ x y : Fin n, s(x, y) ∈ F →
          (evalRel relPredH1Two G ![] v x y ↔ f s(x, y) = true)} ≤
      Real.exp (-(1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-281 * (F.card : ℝ))) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / 2) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  have hp_eq : (p : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / 2)) := rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp_half : (p : ℝ) ≤ 1 / 2 := by
    rw [hp_eq]
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have : (4 : ℝ) = ((16 : ℝ)) ^ ((1 : ℝ) / 2) := by
        have h16 : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h16, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [this]; exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num)
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
    calc ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
      _ ≤ 1 / 2 := by norm_num
  set Ubase : Finset (Sym2 (Fin n)) :=
    (allEdges n).filter fun a => (∃ v ∈ Vset2 n, v ∈ a) ∧ (∀ z ∈ a, z ∈ Vset2 n ∪ suppVerts2 F)
  have hUbase_sub : Ubase ⊆ allEdges n := Finset.filter_subset _ _
  let IsoV : Finset (Sym2 (Fin n)) → Finset (Fin n) := fun Hbase =>
    (Vset2 n \ suppVerts2 F).filter fun v => ∀ u ∈ Vset2 n ∪ suppVerts2 F, s(v, u) ∉ Hbase
  let Ucut : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) := fun Hbase =>
    (allEdges n \ Ubase).filter fun a => ∃ v ∈ IsoV Hbase, ∃ w ∈ Wset2 n \ suppVerts2 F, a = s(v, w)
  have hUcut : ∀ Hbase ⊆ Ubase, Ucut Hbase ⊆ allEdges n \ Ubase := fun _ _ => Finset.filter_subset _ _
  let A : Finset (Sym2 (Fin n)) → Prop := fun Hout =>
    (((allEdges n).filter (fun e => e ∈ Hout ∧ ∀ z ∈ e, z ∈ Vset2 n)).card ≤ mV2 n / 4) ∧
    (∀ z ∈ suppVerts2 F, (((Vset2 n).filter (fun w => s(z, w) ∈ Hout)).card : ℝ) ≤ 4 * Real.log (n : ℝ) + 4) ∧
    (∀ x y : Fin n, x ≠ y → ((allTriWitnesses2 x y Hout).card : ℝ) ≤ 136 * (n : ℝ) ^ ((1 : ℝ) / 2)) ∧
    (∀ e ∈ F, (1 : ℝ) / 2048 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privTriWitnesses2 F e Hout).card : ℝ))
  let Ftrue : Finset (Sym2 (Fin n)) := F.filter (fun e => f e = true)
  let Ffalse : Finset (Sym2 (Fin n)) := F.filter (fun e => f e = false)
  let B : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop := fun Hout Hcut =>
    ∀ v ∈ IsoV (Hout ∩ Ubase),
      ¬ ((∀ e ∈ Ftrue, ∃ w3 ∈ privTriWitnesses2 F e Hout, s(v, w3) ∈ Hcut) ∧
         (∀ e ∈ Ffalse, ∀ w3 ∈ allTriWitnessesSym2 e Hout ∩ (Wset2 n \ suppVerts2 F), s(v, w3) ∉ Hcut))
  have hsub : {G : SimpleGraph (Fin n) |
        GoodIsoV2 n G ∧ GoodDegV2 n G ∧ GoodXYTri2 n G ∧
        (∀ e ∈ F, (1 : ℝ) / 2048 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
          ((privTriWitnesses2 F e (edgeFinset n G)).card : ℝ)) ∧
        ¬ ∃ v : Fin n, ∀ x y : Fin n, s(x, y) ∈ F →
          (evalRel relPredH1Two G ![] v x y ↔ f s(x, y) = true)} ⊆
      {G : SimpleGraph (Fin n) |
        let Hbase := edgeFinset n G ∩ Ubase
        let Uout := allEdges n \ Ucut Hbase
        A (edgeFinset n G ∩ Uout) ∧ B (edgeFinset n G ∩ Uout) (edgeFinset n G ∩ Ucut Hbase)} := by
    intro G ⟨hIso, hDegV, hXYT, hPriv, hNoV⟩
    dsimp only [Set.mem_ofPred_eq]
    set Hbase := edgeFinset n G ∩ Ubase
    set Uout := allEdges n \ Ucut Hbase
    set Hout := edgeFinset n G ∩ Uout
    set Hcut := edgeFinset n G ∩ Ucut Hbase
    have hUbase_sub_out : Ubase ⊆ Uout := by
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨hUbase_sub ha, fun hm => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 ha⟩
    have hHout_base : Hout ∩ Ubase = Hbase := by
      dsimp only [Hout, Hbase]
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hUbase_sub_out]
    have hHout_sub : Hout ⊆ edgeFinset n G := Finset.inter_subset_left
    -- Key invariance: any vertex adjacent to z ∈ suppVerts2 F in G is NOT in IsoV Hbase
    have hnot_IsoV_of_adj_VF : ∀ z ∈ suppVerts2 F, ∀ w : Fin n, s(w, z) ∈ edgeFinset n G → w ∉ IsoV Hbase := by
      intro z hz w hwz hw_iso
      have hw_V : w ∈ Vset2 n := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw_iso).1).1
      have hmem_Ub : s(w, z) ∈ Ubase := by
        refine Finset.mem_filter.mpr ⟨edgeFinset_subset_allEdges n G hwz, ⟨w, hw_V, Sym2.mem_mk_left w z⟩, fun u hu => ?_⟩
        rw [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · exact Finset.mem_union_left _ hw_V
        · exact Finset.mem_union_right _ hz
      exact (Finset.mem_filter.mp hw_iso).2 z (Finset.mem_union_right _ hz) (Finset.mem_inter.mpr ⟨hwz, hmem_Ub⟩)
    -- Therefore any edge with neither endpoint in IsoV Hbase is NOT in Ucut Hbase
    have hnot_Ucut_of : ∀ u w : Fin n, u ∉ IsoV Hbase → w ∉ IsoV Hbase → s(u, w) ∉ Ucut Hbase := by
      intro u w hu hw hm
      obtain ⟨_, v, hv, _, _, heq⟩ := Finset.mem_filter.mp hm
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hu hv
      · exact hw hv
    -- Hence for any x, y ∈ suppVerts2 F and w3 ∉ IsoV Hbase, w3 ∈ allTriWitnesses2 x y Hout ↔ w3 ∈ allTriWitnesses2 x y G
    have htri_iff : ∀ x y : Fin n, x ∈ suppVerts2 F → y ∈ suppVerts2 F → ∀ w3 : Fin n, w3 ∉ IsoV Hbase →
        (w3 ∈ allTriWitnesses2 x y Hout ↔ w3 ∈ allTriWitnesses2 x y (edgeFinset n G)) := by
      intro x y hx hy w3 hw3
      simp only [allTriWitnesses2, triEdges2, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨w1, w2⟩, ⟨h1, h2, h12⟩, h13, h23⟩
        exact ⟨(w1, w2), ⟨hHout_sub h1, hHout_sub h2, hHout_sub h12⟩, hHout_sub h13, hHout_sub h23⟩
      · rintro ⟨⟨w1, w2⟩, ⟨h1, h2, h12⟩, h13, h23⟩
        have hw1 : w1 ∉ IsoV Hbase := hnot_IsoV_of_adj_VF x hx w1 h1
        have hw2 : w2 ∉ IsoV Hbase := hnot_IsoV_of_adj_VF y hy w2 h2
        have hx_n : x ∉ IsoV Hbase := fun hm => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 hx
        have hy_n : y ∉ IsoV Hbase := fun hm => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 hy
        refine ⟨(w1, w2), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · exact Finset.mem_inter.mpr ⟨h1, Finset.mem_sdiff.mpr ⟨edgeFinset_subset_allEdges n G h1, hnot_Ucut_of w1 x hw1 hx_n⟩⟩
        · exact Finset.mem_inter.mpr ⟨h2, Finset.mem_sdiff.mpr ⟨edgeFinset_subset_allEdges n G h2, hnot_Ucut_of w2 y hw2 hy_n⟩⟩
        · exact Finset.mem_inter.mpr ⟨h12, Finset.mem_sdiff.mpr ⟨edgeFinset_subset_allEdges n G h12, hnot_Ucut_of w1 w2 hw1 hw2⟩⟩
        · exact Finset.mem_inter.mpr ⟨h13, Finset.mem_sdiff.mpr ⟨edgeFinset_subset_allEdges n G h13, hnot_Ucut_of w1 w3 hw1 hw3⟩⟩
        · exact Finset.mem_inter.mpr ⟨h23, Finset.mem_sdiff.mpr ⟨edgeFinset_subset_allEdges n G h23, hnot_Ucut_of w2 w3 hw2 hw3⟩⟩
    have hpriv_eq : ∀ e ∈ F, privTriWitnesses2 F e Hout = privTriWitnesses2 F e (edgeFinset n G) := by
      intro e he
      ext w3
      simp only [privTriWitnesses2, Finset.mem_filter]
      refine and_congr_right fun hw3 => ?_
      have hw3_notIso : w3 ∉ IsoV Hbase := by
        intro hm
        have hV : w3 ∈ Vset2 n := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).1
        have hW : w3 ∈ Wset2 n := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw3).1 |>.1
        exact (Finset.mem_sdiff.mp hW).2 hV
      refine and_congr ?_ ?_
      · refine exists_congr fun x => exists_congr fun y => and_congr_right fun hxy => ?_
        have hxF : x ∈ suppVerts2 F := by
          simp only [suppVerts2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨e, he, hxy ▸ Sym2.mem_mk_left x y⟩
        have hyF : y ∈ suppVerts2 F := by
          simp only [suppVerts2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨e, he, hxy ▸ Sym2.mem_mk_right x y⟩
        exact htri_iff x y hxF hyF w3 hw3_notIso
      · refine forall₂_congr fun e' he' => forall₂_congr fun x' y' => imp_congr_right fun hxy' => not_congr ?_
        have he'F : e' ∈ F := (Finset.mem_sdiff.mp he').1
        have hx'F : x' ∈ suppVerts2 F := by
          simp only [suppVerts2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨e', he'F, hxy' ▸ Sym2.mem_mk_left x' y'⟩
        have hy'F : y' ∈ suppVerts2 F := by
          simp only [suppVerts2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨e', he'F, hxy' ▸ Sym2.mem_mk_right x' y'⟩
        exact htri_iff x' y' hx'F hy'F w3 hw3_notIso
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · have hsub_i : (allEdges n).filter (fun e => e ∈ Hout ∧ ∀ z ∈ e, z ∈ Vset2 n) ⊆
          (allEdges n).filter (fun e => e ∈ edgeFinset n G ∧ ∀ z ∈ e, z ∈ Vset2 n) := by
        intro a ha
        obtain ⟨ha1, ha2, ha3⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨ha1, hHout_sub ha2, ha3⟩
      exact (Finset.card_le_card hsub_i).trans hIso
    · intro z _
      have hsub_d : (Vset2 n).filter (fun w => s(z, w) ∈ Hout) ⊆ (Vset2 n).filter (fun w => G.Adj z w) := by
        intro w hw
        obtain ⟨hwV, hzw⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hwV, mem_edgeFinset.mp (hHout_sub hzw)⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub_d)).trans (hDegV z)
    · intro x y hxy
      have hsub_t : allTriWitnesses2 x y Hout ⊆ allTriWitnesses2 x y (edgeFinset n G) := by
        intro w3 hw3
        obtain ⟨_, ⟨w1, w2⟩, hp, h13, h23⟩ := Finset.mem_filter.mp hw3
        obtain ⟨_, h1, h2, h12⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (w1, w2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHout_sub h1, hHout_sub h2, hHout_sub h12⟩,
          hHout_sub h13, hHout_sub h23⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub_t)).trans (hXYT x y hxy)
    · intro e he; rw [hpriv_eq e he]; exact hPriv e he
    · intro v hv ⟨hT, hF⟩
      rw [hHout_base] at hv
      apply hNoV
      refine ⟨v, fun x y hxyF => ?_⟩
      have hxF : x ∈ suppVerts2 F := by
        simp only [suppVerts2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨s(x, y), hxyF, Sym2.mem_mk_left x y⟩
      have hyF : y ∈ suppVerts2 F := by
        simp only [suppVerts2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨s(x, y), hxyF, Sym2.mem_mk_right x y⟩
      rw [evalRel_relPredH1Two]
      cases hfb : f s(x, y) with
      | true =>
        simp only [iff_true]
        obtain ⟨w3, hw3_p, hvw3⟩ := hT s(x, y) (Finset.mem_filter.mpr ⟨hxyF, hfb⟩)
        rw [hpriv_eq s(x, y) hxyF] at hw3_p
        obtain ⟨_, ⟨x', y', hxy', htri'⟩, _⟩ := Finset.mem_filter.mp hw3_p
        have htri : w3 ∈ allTriWitnesses2 x y (edgeFinset n G) := by
          rw [Sym2.eq_iff] at hxy'
          rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact htri'
          · rwa [allTriWitnesses2_symm] at htri'
        obtain ⟨_, ⟨w1, w2⟩, hp, h13, h23⟩ := Finset.mem_filter.mp htri
        obtain ⟨_, h1, h2, h12⟩ := Finset.mem_filter.mp hp
        refine ⟨w1, w2, w3, mem_edgeFinset.mp h1, mem_edgeFinset.mp h2, mem_edgeFinset.mp h12,
          mem_edgeFinset.mp h13, mem_edgeFinset.mp h23,
          (mem_edgeFinset.mp (Finset.mem_inter.mp hvw3).1).symm⟩
      | false =>
        simp only [Bool.false_eq_true, iff_false]
        rintro ⟨w1, w2, w3, h1, h2, h12, h13, h23, h3v⟩
        have hvw3_G : s(v, w3) ∈ edgeFinset n G := by
          rw [mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact h3v.symm
        have hv_V : v ∈ Vset2 n := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
        have hw3_notVU : w3 ∉ Vset2 n ∪ suppVerts2 F := by
          intro hm
          have hmem_Ub : s(v, w3) ∈ Ubase := by
            refine Finset.mem_filter.mpr ⟨edgeFinset_subset_allEdges n G hvw3_G, ⟨v, hv_V, Sym2.mem_mk_left v w3⟩, fun u hu => ?_⟩
            rw [Sym2.mem_iff] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_union_left _ hv_V
            · exact hm
          exact (Finset.mem_filter.mp hv).2 w3 hm (Finset.mem_inter.mpr ⟨hvw3_G, hmem_Ub⟩)
        have hw3_W : w3 ∈ Wset2 n \ suppVerts2 F := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hw3_notVU (Finset.mem_union_left _ h)⟩,
            fun h => hw3_notVU (Finset.mem_union_right _ h)⟩
        have hw3_notIso : w3 ∉ IsoV Hbase := fun hm =>
          hw3_notVU (Finset.mem_union_left _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).1)
        have hw3_triG : w3 ∈ allTriWitnesses2 x y (edgeFinset n G) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (w1, w2),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_edgeFinset.mpr h1, mem_edgeFinset.mpr h2, mem_edgeFinset.mpr h12⟩,
            mem_edgeFinset.mpr h13, mem_edgeFinset.mpr h23⟩
        have hw3_triOut : w3 ∈ allTriWitnesses2 x y Hout := (htri_iff x y hxF hyF w3 hw3_notIso).mpr hw3_triG
        have hw3_sym : w3 ∈ allTriWitnessesSym2 s(x, y) Hout :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, rfl, hw3_triOut⟩
        have hvw3_notUb : s(v, w3) ∉ Ubase := by
          intro hm
          exact hw3_notVU ((Finset.mem_filter.mp hm).2.2 w3 (Sym2.mem_mk_right v w3))
        have hvw3_cut : s(v, w3) ∈ Hcut :=
          Finset.mem_inter.mpr ⟨hvw3_G, Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨edgeFinset_subset_allEdges n G hvw3_G, hvw3_notUb⟩, v, hv, w3, hw3_W, rfl⟩⟩
        exact hF s(x, y) (Finset.mem_filter.mpr ⟨hxyF, hfb⟩) w3 (Finset.mem_inter.mpr ⟨hw3_sym, hw3_W⟩) hvw3_cut
  have hmono := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub)
  rw [← measureReal_def, ← measureReal_def] at hmono
  refine hmono.trans ?_
  refine binomialRandom_real_cond_dyn_le n p Ubase hUbase_sub Ucut hUcut A B
    (Real.exp (-(1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-281 * (F.card : ℝ)))) (Real.exp_nonneg _) ?_
  intro Hbase hHb Hout _hHout_sub hHout_base ⟨hIso, hDegV, hXYT, hPriv⟩
  -- Step 1: |IsoV Hbase| ≥ (1/16) * n^{1/2}
  have hIso_card : (1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((IsoV Hbase).card : ℝ) := by
    let E_VV := (allEdges n).filter (fun e => e ∈ Hout ∧ ∀ z ∈ e, z ∈ Vset2 n)
    let BadVV := E_VV.biUnion (fun e => Finset.univ.filter (fun v : Fin n => v ∈ e))
    let BadVF := (suppVerts2 F).biUnion (fun z => (Vset2 n).filter (fun v => s(z, v) ∈ Hout))
    have hcovV : Vset2 n ⊆ IsoV Hbase ∪ suppVerts2 F ∪ BadVV ∪ BadVF := by
      intro v hv
      by_cases h1 : v ∈ suppVerts2 F
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
      · by_cases h2 : ∀ u ∈ Vset2 n ∪ suppVerts2 F, s(v, u) ∉ Hbase
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, h1⟩, h2⟩)))
        · push Not at h2
          obtain ⟨u, hu, hvu⟩ := h2
          have hvu_out : s(v, u) ∈ Hout := by rw [← hHout_base] at hvu; exact (Finset.mem_inter.mp hvu).1
          rcases Finset.mem_union.mp hu with huV | huF
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            refine Finset.mem_biUnion.mpr ⟨s(v, u), Finset.mem_filter.mpr ⟨hUbase_sub (hHb hvu), hvu_out, fun z hz => ?_⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v u⟩⟩
            rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
          · refine Finset.mem_union_right _ ?_
            refine Finset.mem_biUnion.mpr ⟨u, huF, Finset.mem_filter.mpr ⟨hv, by simpa [Sym2.eq_swap] using hvu_out⟩⟩
    have hBadVV_card : BadVV.card ≤ 2 * (mV2 n / 4) := by
      calc BadVV.card
        _ ≤ ∑ e ∈ E_VV, (Finset.univ.filter (fun v : Fin n => v ∈ e)).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ E_VV, 2 := by
            refine Finset.sum_le_sum fun e _ => ?_
            induction e using Sym2.ind with
            | _ a b =>
              have hs : Finset.univ.filter (fun v : Fin n => v ∈ s(a, b)) ⊆ {a, b} := by
                intro z hz; have := (Finset.mem_filter.mp hz).2; rw [Sym2.mem_iff] at this
                simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
              exact (Finset.card_le_card hs).trans Finset.card_le_two
        _ = 2 * E_VV.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * (mV2 n / 4) := Nat.mul_le_mul_left 2 hIso
    have hBadVF_card : (BadVF.card : ℝ) ≤ ((suppVerts2 F).card : ℝ) * (4 * Real.log (n : ℝ) + 4) := by
      calc (BadVF.card : ℝ)
        _ ≤ ∑ z ∈ suppVerts2 F, (((Vset2 n).filter (fun v => s(z, v) ∈ Hout)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ suppVerts2 F, (4 * Real.log (n : ℝ) + 4) := Finset.sum_le_sum hDegV
        _ = ((suppVerts2 F).card : ℝ) * (4 * Real.log (n : ℝ) + 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hV_le : ((Vset2 n).card : ℝ) ≤ ((IsoV Hbase).card : ℝ) + ((suppVerts2 F).card : ℝ) +
        (2 * (mV2 n / 4) : ℕ) + (BadVF.card : ℝ) := by
      have h3 : (Vset2 n).card ≤ (IsoV Hbase).card + (suppVerts2 F).card + 2 * (mV2 n / 4) + BadVF.card :=
        ((Finset.card_le_card hcovV).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))).trans
          (Nat.add_le_add_right (Nat.add_le_add_left hBadVV_card _) _)
      exact_mod_cast h3
    have hmV_eq : (Vset2 n).card = mV2 n := card_Vset2_eq (by omega)
    have hdiv_le : ((2 * (mV2 n / 4) : ℕ) : ℝ) ≤ (mV2 n : ℝ) / 2 := by
      have hnat : 4 * (mV2 n / 4) ≤ mV2 n := Nat.mul_div_le (mV2 n) 4
      have hr : (4 : ℝ) * ((mV2 n / 4 : ℕ) : ℝ) ≤ (mV2 n : ℝ) := by exact_mod_cast hnat
      push_cast; linarith
    rw [hmV_eq] at hV_le
    linarith
  -- Step 2: Independent stars U(v) for v ∈ IsoV Hbase
  let W_clean : Finset (Fin n) := Wset2 n \ suppVerts2 F
  let U : Fin n → Finset (Sym2 (Fin n)) := fun v => W_clean.image (fun w => s(v, w))
  have hU_sub_cut : ∀ v ∈ IsoV Hbase, U v ⊆ Ucut Hbase := by
    intro v hv a ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
    have hv_V : v ∈ Vset2 n := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
    have hw_notV : w ∉ Vset2 n := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2
    have hw_notF : w ∉ suppVerts2 F := (Finset.mem_sdiff.mp hw).2
    have hne : v ≠ w := fun h => hw_notV (h ▸ hv_V)
    have hall : s(v, w) ∈ allEdges n := by rw [mem_allEdges, Sym2.mk_isDiag_iff]; exact hne
    have hnotUb : s(v, w) ∉ Ubase := by
      intro hm
      have hw_mem := (Finset.mem_filter.mp hm).2.2 w (Sym2.mem_mk_right v w)
      rcases Finset.mem_union.mp hw_mem with h1 | h2
      · exact hw_notV h1
      · exact hw_notF h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hall, hnotUb⟩, v, hv, w, hw, rfl⟩
  have hU_sub : ∀ v ∈ IsoV Hbase, U v ⊆ allEdges n := fun v hv =>
    (hU_sub_cut v hv).trans ((hUcut Hbase hHb).trans Finset.sdiff_subset)
  have hU_disj : (IsoV Hbase : Set (Fin n)).PairwiseDisjoint U := by
    intro v1 hv1 v2 hv2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp ha1
    obtain ⟨w2, hw2, heq⟩ := Finset.mem_image.mp ha2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne h1.symm
    · have hv2_V : v2 ∈ Vset2 n := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv2).1).1
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw1).1).2 (h1 ▸ hv2_V)
  let FailV : Fin n → Finset (Sym2 (Fin n)) → Prop := fun v H =>
    ¬ ((∀ e ∈ Ftrue, ∃ w3 ∈ privTriWitnesses2 F e Hout, s(v, w3) ∈ H) ∧
       (∀ e ∈ Ffalse, ∀ w3 ∈ allTriWitnessesSym2 e Hout ∩ W_clean, s(v, w3) ∉ H))
  have hset_eq : {G : SimpleGraph (Fin n) | B Hout (edgeFinset n G ∩ Ucut Hbase)} =
      {G : SimpleGraph (Fin n) | ∀ v ∈ IsoV Hbase, FailV v (edgeFinset n G ∩ U v)} := by
    ext G
    simp only [Set.mem_ofPred_eq, B, hHout_base, FailV]
    refine forall₂_congr fun v hv => not_congr (and_congr ?_ ?_)
    · refine forall₂_congr fun e he => exists_congr fun w3 => and_congr_right fun hw3 => ?_
      have hw3_W : w3 ∈ W_clean := by
        have h1 := (Finset.mem_filter.mp hw3).1
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1 |>.1, (Finset.mem_sdiff.mp h1).2⟩
      have hmemU : s(v, w3) ∈ U v := Finset.mem_image.mpr ⟨w3, hw3_W, rfl⟩
      simp only [Finset.mem_inter, hmemU, hU_sub_cut v hv hmemU, and_true]
    · refine forall₂_congr fun e he => forall₂_congr fun w3 hw3 => not_congr ?_
      have hmemU : s(v, w3) ∈ U v := Finset.mem_image.mpr ⟨w3, (Finset.mem_inter.mp hw3).2, rfl⟩
      simp only [Finset.mem_inter, hmemU, hU_sub_cut v hv hmemU, and_true]
  rw [hset_eq, binomialRandom_real_indep_finset n p (IsoV Hbase) U hU_sub hU_disj FailV]
  -- Step 3: For each v ∈ IsoV Hbase, bound P(FailV v) ≤ 1 - exp(-281 * |F|)
  have hFail_le : ∀ v ∈ IsoV Hbase,
      (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | FailV v (edgeFinset n G ∩ U v)} ≤
      1 - Real.exp (-281 * (F.card : ℝ)) := by
    intro v hv
    have hv_V : v ∈ Vset2 n := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
    let Forb : Finset (Fin n) := Ffalse.biUnion (fun e => allTriWitnessesSym2 e Hout ∩ W_clean)
    let Eforb : Finset (Sym2 (Fin n)) := Forb.image (fun w => s(v, w))
    let Epriv : Sym2 (Fin n) → Finset (Sym2 (Fin n)) := fun e =>
      (privTriWitnesses2 F e Hout).image (fun w => s(v, w))
    have hEforb_sub : Eforb ⊆ U v := by
      intro a ha
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨_, _, hw'⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_image.mpr ⟨w, (Finset.mem_inter.mp hw').2, rfl⟩
    have hEpriv_sub : ∀ e ∈ Ftrue, Epriv e ⊆ U v := by
      intro e _ a ha
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
      have h1 := (Finset.mem_filter.mp hw).1
      have hwW : w ∈ W_clean := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1, (Finset.mem_sdiff.mp h1).2⟩
      exact Finset.mem_image.mpr ⟨w, hwW, rfl⟩
    -- Use Option (Sym2 (Fin n)) to index {none ↦ Eforb, some e ↦ Epriv e}
    let Idx : Finset (Option (Sym2 (Fin n))) := insert none (Ftrue.image some)
    let Uidx : Option (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) := fun o =>
      match o with | none => Eforb | some e => Epriv e
    have hUidx_sub : ∀ o ∈ Idx, Uidx o ⊆ allEdges n := by
      intro o ho
      cases o with
      | none => exact hEforb_sub.trans (hU_sub v hv)
      | some e =>
        have he : e ∈ Ftrue := by
          simp only [Idx, Finset.mem_insert, Finset.mem_image, Option.some.injEq, reduceCtorEq, false_or] at ho
          obtain ⟨e', he', rfl⟩ := ho; exact he'
        exact (hEpriv_sub e he).trans (hU_sub v hv)
    have hUidx_disj : (Idx : Set (Option (Sym2 (Fin n)))).PairwiseDisjoint Uidx := by
      intro o1 ho1 o2 ho2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha1 ha2
      have h_inj : ∀ w1 ∈ W_clean, ∀ w2 ∈ W_clean, s(v, w1) = s(v, w2) → w1 = w2 := by
        intro w1 hw1 w2 hw2 heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd (h ▸ hv_V) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw2).1).2
      cases o1 with
      | none =>
        cases o2 with
        | none => exact hne rfl
        | some e2 =>
          have he2 : e2 ∈ Ftrue := by
            rcases Finset.mem_insert.mp ho2 with h | h
            · cases h
            · obtain ⟨e', he', h'⟩ := Finset.mem_image.mp h; cases Option.some.inj h'; exact he'
          obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp ha1
          obtain ⟨w2, hw2, heq⟩ := Finset.mem_image.mp ha2
          obtain ⟨e1, he1, hw1_mem⟩ := Finset.mem_biUnion.mp hw1
          have hw1_W : w1 ∈ W_clean := (Finset.mem_inter.mp hw1_mem).2
          have hw2_W : w2 ∈ W_clean := by
            have h1 := (Finset.mem_filter.mp hw2).1
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1, (Finset.mem_sdiff.mp h1).2⟩
          have hw_eq : w1 = w2 := h_inj w1 hw1_W w2 hw2_W heq.symm
          subst hw_eq
          have he12 : e1 ≠ e2 := by
            intro h; subst h
            have ht := (Finset.mem_filter.mp he2).2
            have hf := (Finset.mem_filter.mp he1).2
            rw [ht] at hf; exact Bool.noConfusion hf
          obtain ⟨_, x1, y1, hxy1, htri1⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hw1_mem).1
          exact (Finset.mem_filter.mp hw2).2.2 e1
            (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he1).1, by simp [he12]⟩) x1 y1 hxy1 htri1
      | some e1 =>
        cases o2 with
        | none =>
          have he1 : e1 ∈ Ftrue := by
            rcases Finset.mem_insert.mp ho1 with h | h
            · cases h
            · obtain ⟨e', he', h'⟩ := Finset.mem_image.mp h; cases Option.some.inj h'; exact he'
          obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp ha1
          obtain ⟨w2, hw2, heq⟩ := Finset.mem_image.mp ha2
          obtain ⟨e2, he2, hw2_mem⟩ := Finset.mem_biUnion.mp hw2
          have hw1_W : w1 ∈ W_clean := by
            have h1 := (Finset.mem_filter.mp hw1).1
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1, (Finset.mem_sdiff.mp h1).2⟩
          have hw2_W : w2 ∈ W_clean := (Finset.mem_inter.mp hw2_mem).2
          have hw_eq : w1 = w2 := h_inj w1 hw1_W w2 hw2_W heq.symm
          subst hw_eq
          have he12 : e2 ≠ e1 := by
            intro h; subst h
            have ht := (Finset.mem_filter.mp he1).2
            have hf := (Finset.mem_filter.mp he2).2
            rw [ht] at hf; exact Bool.noConfusion hf
          obtain ⟨_, x2, y2, hxy2, htri2⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hw2_mem).1
          exact (Finset.mem_filter.mp hw1).2.2 e2
            (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he2).1, by simp [he12]⟩) x2 y2 hxy2 htri2
        | some e2 =>
          have he1 : e1 ∈ Ftrue := by
            rcases Finset.mem_insert.mp ho1 with h | h
            · cases h
            · obtain ⟨e', he', h'⟩ := Finset.mem_image.mp h; cases Option.some.inj h'; exact he'
          have he2 : e2 ∈ Ftrue := by
            rcases Finset.mem_insert.mp ho2 with h | h
            · cases h
            · obtain ⟨e', he', h'⟩ := Finset.mem_image.mp h; cases Option.some.inj h'; exact he'
          have he12 : e1 ≠ e2 := fun h => hne (congrArg some h)
          obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp ha1
          obtain ⟨w2, hw2, heq⟩ := Finset.mem_image.mp ha2
          have hw1_W : w1 ∈ W_clean := by
            have h1 := (Finset.mem_filter.mp hw1).1
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1, (Finset.mem_sdiff.mp h1).2⟩
          have hw2_W : w2 ∈ W_clean := by
            have h1 := (Finset.mem_filter.mp hw2).1
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1, (Finset.mem_sdiff.mp h1).2⟩
          have hw_eq : w1 = w2 := h_inj w1 hw1_W w2 hw2_W heq.symm
          subst hw_eq
          exact Finset.disjoint_left.mp (disjoint_privTriWitnesses2 F Hout (Finset.mem_filter.mp he1).1 (Finset.mem_filter.mp he2).1 he12) hw1 hw2
    let GoodO : Option (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop := fun o H =>
      match o with | none => H = ∅ | some _ => H.Nonempty
    have hcomp : {G : SimpleGraph (Fin n) | ∀ o ∈ Idx, GoodO o (edgeFinset n G ∩ Uidx o)} =
        {G : SimpleGraph (Fin n) | ¬ FailV v (edgeFinset n G ∩ U v)} := by
      ext G
      simp only [Set.mem_ofPred_eq, FailV, not_not]
      constructor
      · intro hG
        refine ⟨fun e he => ?_, fun e he w3 hw3 hmem => ?_⟩
        · have hne := hG (some e) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some he))
          obtain ⟨a, ha⟩ := hne
          obtain ⟨haG, haE⟩ := Finset.mem_inter.mp ha
          obtain ⟨w3, hw3, rfl⟩ := Finset.mem_image.mp haE
          exact ⟨w3, hw3, Finset.mem_inter.mpr ⟨haG, hEpriv_sub e he haE⟩⟩
        · have hemp := hG none (Finset.mem_insert_self _ _)
          have hmem_forb : s(v, w3) ∈ Eforb := Finset.mem_image.mpr ⟨w3, Finset.mem_biUnion.mpr ⟨e, he, hw3⟩, rfl⟩
          have hmem_inter : s(v, w3) ∈ edgeFinset n G ∩ Eforb :=
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hmem).1, hmem_forb⟩
          rw [hemp] at hmem_inter
          exact Finset.notMem_empty _ hmem_inter
      · intro ⟨hT, hF⟩ o ho
        cases o with
        | none =>
          ext a; simp only [Finset.mem_inter, Uidx, Finset.notMem_empty, iff_false, not_and]
          intro haG haE
          obtain ⟨w3, hw3, rfl⟩ := Finset.mem_image.mp haE
          obtain ⟨e, he, hw3_m⟩ := Finset.mem_biUnion.mp hw3
          exact hF e he w3 hw3_m (Finset.mem_inter.mpr ⟨haG, hEforb_sub haE⟩)
        | some e =>
          have he : e ∈ Ftrue := by
            simp only [Idx, Finset.mem_insert, Finset.mem_image, Option.some.injEq, reduceCtorEq, false_or] at ho
            obtain ⟨e', he', rfl⟩ := ho; exact he'
          obtain ⟨w3, hw3, hmem⟩ := hT e he
          exact ⟨s(v, w3), Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hmem).1, Finset.mem_image_of_mem _ hw3⟩⟩
    -- P(FailV v) = 1 - P(¬ FailV v)
    have hprob_compl : (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | FailV v (edgeFinset n G ∩ U v)} =
        1 - (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | ¬ FailV v (edgeFinset n G ∩ U v)} := by
      have h1 := measureReal_compl_eq p {G : SimpleGraph (Fin n) | FailV v (edgeFinset n G ∩ U v)}
      have heq_c : ({G : SimpleGraph (Fin n) | FailV v (edgeFinset n G ∩ U v)})ᶜ =
          {G : SimpleGraph (Fin n) | ¬ FailV v (edgeFinset n G ∩ U v)} := rfl
      rw [heq_c] at h1; linarith
    rw [hprob_compl, ← hcomp, binomialRandom_real_indep_finset n p Idx Uidx hUidx_sub hUidx_disj GoodO]
    have hprod_ge : Real.exp (-281 * (F.card : ℝ)) ≤
        ∏ o ∈ Idx, (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | GoodO o (edgeFinset n G ∩ Uidx o)} := by
      have hnot_mem : (none : Option (Sym2 (Fin n))) ∉ Ftrue.image some := by simp
      rw [Finset.prod_insert hnot_mem, Finset.prod_image (fun _ _ _ _ h => Option.some.inj h)]
      -- Factor 1: none (no edge in Eforb) ≥ exp(-272 * |F|)
      have hforb_ge : Real.exp (-272 * (F.card : ℝ)) ≤
          (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Eforb = ∅} := by
        have hcyl := binomialRandom_real_edge_cylinder n p Eforb ∅ (hEforb_sub.trans (hU_sub v hv)) (Finset.empty_subset _)
        simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero] at hcyl
        dsimp only [edgeFinset]
        rw [hcyl]
        have h1mp : Real.exp (-2 * (p : ℝ)) ≤ 1 - (p : ℝ) := by
          -- For 0 ≤ x ≤ 1/2, exp(-2x) ≤ 1 - x (since 1 + 2x ≤ exp(2x) and (1 - x)(1 + 2x) = 1 + x - 2x^2 ≥ 1)
          have hpos : (0 : ℝ) < 1 + 2 * (p : ℝ) := by linarith [p.2.1]
          have hmul : 1 ≤ (1 - (p : ℝ)) * (1 + 2 * (p : ℝ)) := by nlinarith [p.2.1]
          have hexp : 1 + 2 * (p : ℝ) ≤ Real.exp (2 * (p : ℝ)) := by linarith [Real.add_one_le_exp (2 * (p : ℝ))]
          rw [show -2 * (p : ℝ) = -(2 * (p : ℝ)) by ring, Real.exp_neg]
          calc (Real.exp (2 * (p : ℝ)))⁻¹ ≤ (1 + 2 * (p : ℝ))⁻¹ := inv_anti₀ hpos hexp
            _ ≤ 1 - (p : ℝ) := by rw [inv_le_iff_one_le_mul₀' hpos]; linarith
        have hcard_forb : (Eforb.card : ℝ) ≤ (F.card : ℝ) * (136 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
          have h1 : Eforb.card ≤ Forb.card := Finset.card_image_le
          have h2 : (Forb.card : ℝ) ≤ (Ffalse.card : ℝ) * (136 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
            calc (Forb.card : ℝ)
              _ ≤ ∑ e ∈ Ffalse, (((allTriWitnessesSym2 e Hout ∩ W_clean).card : ℝ)) := by
                  exact_mod_cast Finset.card_biUnion_le
              _ ≤ ∑ _e ∈ Ffalse, (136 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
                  refine Finset.sum_le_sum fun e he => ?_
                  have heF : e ∈ F := (Finset.mem_filter.mp he).1
                  induction e using Sym2.ind with
                  | _ a b =>
                    have hab : a ≠ b := by
                      have := mem_allEdges.mp (hF_edges heF)
                      rwa [Sym2.mk_isDiag_iff] at this
                    have hsub_i : allTriWitnessesSym2 s(a, b) Hout ∩ W_clean ⊆ allTriWitnesses2 a b Hout := by
                      rw [allTriWitnessesSym2_eq]; exact Finset.inter_subset_left
                    exact (Nat.cast_le.mpr (Finset.card_le_card hsub_i)).trans (hXYT a b hab)
              _ = (Ffalse.card : ℝ) * (136 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
          have h3 : (Ffalse.card : ℝ) ≤ (F.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
          calc (Eforb.card : ℝ) ≤ (Forb.card : ℝ) := Nat.cast_le.mpr h1
            _ ≤ (Ffalse.card : ℝ) * (136 * (n : ℝ) ^ ((1 : ℝ) / 2)) := h2
            _ ≤ (F.card : ℝ) * (136 * (n : ℝ) ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_right h3 (by positivity)
        have hmul_p : (Eforb.card : ℝ) * (p : ℝ) ≤ 136 * (F.card : ℝ) := by
          have hcancel : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-((1 : ℝ) / 2)) = 1 := by
            rw [← Real.rpow_add hn_pos]; norm_num
          rw [hp_eq]
          calc (Eforb.card : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2))
            _ ≤ ((F.card : ℝ) * (136 * (n : ℝ) ^ ((1 : ℝ) / 2))) * (n : ℝ) ^ (-((1 : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_right hcard_forb (by positivity)
            _ = 136 * (F.card : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-((1 : ℝ) / 2))) := by ring
            _ = 136 * (F.card : ℝ) := by rw [hcancel, mul_one]
        calc Real.exp (-272 * (F.card : ℝ))
          _ ≤ Real.exp (-(2 * (Eforb.card : ℝ) * (p : ℝ))) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (-2 * (p : ℝ))) ^ Eforb.card := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (1 - (p : ℝ)) ^ Eforb.card := pow_le_pow_left₀ (Real.exp_nonneg _) h1mp _
      -- Factor 2: ∏ e ∈ Ftrue, P(edgeFinset ∩ Epriv e nonempty) ≥ exp(-9 * |F|)
      have hpriv_ge : Real.exp (-9 * (F.card : ℝ)) ≤
          ∏ e ∈ Ftrue, (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | (edgeFinset n G ∩ Epriv e).Nonempty} := by
        have hterm : ∀ e ∈ Ftrue, Real.exp (-9 : ℝ) ≤
            (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | (edgeFinset n G ∩ Epriv e).Nonempty} := by
          intro e he
          have heF : e ∈ F := (Finset.mem_filter.mp he).1
          have hcard_eq : (Epriv e).card = (privTriWitnesses2 F e Hout).card := by
            refine Finset.card_image_of_injOn ?_
            intro w1 hw1 w2 hw2 heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · have hw2_notV : w2 ∉ Vset2 n := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2).1).1).1).2
              exact absurd (h ▸ hv_V) hw2_notV
          have hcompl_e : (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | (edgeFinset n G ∩ Epriv e).Nonempty} =
              1 - (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Epriv e = ∅} := by
            have h1 := measureReal_compl_eq p {G : SimpleGraph (Fin n) | edgeFinset n G ∩ Epriv e = ∅}
            have heq_c : ({G : SimpleGraph (Fin n) | edgeFinset n G ∩ Epriv e = ∅})ᶜ =
                {G : SimpleGraph (Fin n) | (edgeFinset n G ∩ Epriv e).Nonempty} := by
              ext G; simp [Finset.nonempty_iff_ne_empty]
            rw [heq_c] at h1; exact h1
          rw [hcompl_e]
          have hcyl := binomialRandom_real_edge_cylinder n p (Epriv e) ∅ ((hEpriv_sub e he).trans (hU_sub v hv)) (Finset.empty_subset _)
          simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero] at hcyl
          dsimp only [edgeFinset]
          rw [hcyl]
          have hle_exp : (1 - (p : ℝ)) ^ (Epriv e).card ≤ Real.exp (-(1 : ℝ) / 2048) := by
            have h1 : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by linarith [Real.add_one_le_exp (-(p : ℝ))]
            have hmul : (1 : ℝ) / 2048 ≤ ((Epriv e).card : ℝ) * (p : ℝ) := by
              have hcancel : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-((1 : ℝ) / 2)) = 1 := by
                rw [← Real.rpow_add hn_pos]; norm_num
              rw [hcard_eq, hp_eq]
              calc (1 : ℝ) / 2048 = ((1 : ℝ) / 2048 * (n : ℝ) ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
                    rw [mul_assoc, hcancel, mul_one]
                _ ≤ ((privTriWitnesses2 F e Hout).card : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2)) :=
                    mul_le_mul_of_nonneg_right (hPriv e heF) (by positivity)
            calc (1 - (p : ℝ)) ^ (Epriv e).card
              _ ≤ (Real.exp (-(p : ℝ))) ^ (Epriv e).card := pow_le_pow_left₀ (by linarith [p.2.2]) h1 _
              _ = Real.exp (-(((Epriv e).card : ℝ) * (p : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
              _ ≤ Real.exp (-(1 : ℝ) / 2048) := Real.exp_le_exp.mpr (by linarith)
          -- exp(-9) + exp(-1/2048) ≤ 1:
          -- exp(9) ≥ 2^9 = 512? No, exp(1) ≥ 2.7, exp(9) ≥ (2.7)^9 > 7625 > 4096, and exp(1/2048) ≥ 1 + 1/2048
          have hexp_inv : Real.exp (-(1 : ℝ) / 2048) ≤ 1 - (1 : ℝ) / 4096 := by
            have h1 : 1 + (1 : ℝ) / 2048 ≤ Real.exp ((1 : ℝ) / 2048) := by linarith [Real.add_one_le_exp ((1 : ℝ) / 2048)]
            rw [show -(1 : ℝ) / 2048 = -((1 : ℝ) / 2048) by ring, Real.exp_neg]
            calc (Real.exp ((1 : ℝ) / 2048))⁻¹ ≤ (1 + (1 : ℝ) / 2048)⁻¹ := inv_anti₀ (by norm_num) h1
              _ ≤ 1 - (1 : ℝ) / 4096 := by norm_num
          have hexp9 : Real.exp (-9 : ℝ) ≤ (1 : ℝ) / 4096 := by
            have h1 : (5 : ℝ) / 2 ≤ Real.exp 1 := by
              have hhalf : (3 : ℝ) / 2 ≤ Real.exp ((1 : ℝ) / 2) := by linarith [Real.add_one_le_exp ((1 : ℝ) / 2)]
              have hsq : ((3 : ℝ) / 2) ^ 2 ≤ (Real.exp ((1 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf 2
              have : (Real.exp ((1 : ℝ) / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
              -- (3/2)^2 = 9/4 = 2.25; use (1 + 1/3)^3 = 64/27 = 2.37; or (1 + 1/4)^4 = 625/256 = 2.4414; (2.44)^9 > 3000?
              -- Actually (5/2)^9 = 3814 < 4096! Wait: e^9 ≈ 8103! Let's use (1 + 1/9)^9? No, e ≥ 2.718, (8/3)^9 = 6827 > 4096!
              -- Even simpler: (1 + 1/10)^10? Let's use Real.exp_one_gt_d9!
              linarith [Real.exp_one_gt_d9]
            have h2 : (8 : ℝ) / 3 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h9 : ((8 : ℝ) / 3) ^ (9 : ℕ) ≤ Real.exp 9 := by
              calc ((8 : ℝ) / 3) ^ (9 : ℕ) ≤ (Real.exp 1) ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 9
                _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
            have h4096 : (4096 : ℝ) ≤ ((8 : ℝ) / 3) ^ (9 : ℕ) := by norm_num
            rw [Real.exp_neg]
            exact (inv_anti₀ (by norm_num) (h4096.trans h9)).trans (by norm_num)
          linarith
        calc Real.exp (-9 * (F.card : ℝ))
          _ ≤ Real.exp (-9 * (Ftrue.card : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hle : (Ftrue.card : ℝ) ≤ (F.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
              linarith
          _ = ∏ _e ∈ Ftrue, Real.exp (-9 : ℝ) := by
              rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
          _ ≤ ∏ e ∈ Ftrue, (SimpleGraph.binomialRandom (Fin n) p).real
                {G : SimpleGraph (Fin n) | (edgeFinset n G ∩ Epriv e).Nonempty} :=
              prod_le_prod_of_nonneg Ftrue _ _ (fun _ _ => Real.exp_nonneg _) hterm
      calc Real.exp (-281 * (F.card : ℝ))
        _ = Real.exp (-272 * (F.card : ℝ)) * Real.exp (-9 * (F.card : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul hforb_ge hpriv_ge (Real.exp_nonneg _) measureReal_nonneg
    linarith
  -- Step 4: Multiply across v ∈ IsoV Hbase
  calc ∏ v ∈ IsoV Hbase,
        (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | FailV v (edgeFinset n G ∩ U v)}
    _ ≤ ∏ _v ∈ IsoV Hbase, (1 - Real.exp (-281 * (F.card : ℝ))) :=
        prod_le_prod_of_nonneg (IsoV Hbase) _ _ (fun _ _ => measureReal_nonneg) hFail_le
    _ = (1 - Real.exp (-281 * (F.card : ℝ))) ^ (IsoV Hbase).card := Finset.prod_const _
    _ ≤ (Real.exp (-Real.exp (-281 * (F.card : ℝ)))) ^ (IsoV Hbase).card := by
        refine pow_le_pow_left₀ ?_ ?_ _
        · have : Real.exp (-281 * (F.card : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) F.card])
          linarith
        · linarith [Real.add_one_le_exp (-Real.exp (-281 * (F.card : ℝ)))]
    _ = Real.exp (-((IsoV Hbase).card : ℝ) * Real.exp (-281 * (F.card : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-281 * (F.card : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hpos := Real.exp_pos (-281 * (F.card : ℝ))
        nlinarith

/-- Union-bound `UnivPairs` failure probability for `relPredH1Two` (`q = 2`, `α = 1/2`)
under `G(n, n^{-1/2})`. -/
lemma prob_univ_fail_two_le {n M : ℕ} (hn : 16384 ≤ n) (hα : (0 : ℝ) < (1 : ℝ) / 2)
    (hVF_small : (2 * (M : ℝ)) * (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 1 / 4)
    (hW1_big : (1 : ℝ) / 3 * (n : ℝ) ≤ ((W1set2 n).card : ℝ) - 2 * (M : ℝ))
    (hW2_big : (1 : ℝ) / 4 * (n : ℝ) ≤ ((W2set2 n).card : ℝ) - (2 * (M : ℝ)) * (1 + 2 * (n : ℝ) ^ ((1 : ℝ) / 2)))
    (h_err_small :
      (2 * (20 * Real.log (n : ℝ) + 4) + (1 : ℝ) / 64 +
        (M : ℝ) * (4 * (20 * Real.log (n : ℝ) + 4) + 72)) *
        (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 1 / 2)
    (hIso_big : (1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
      (mV2 n : ℝ) / 2 - (2 * (M : ℝ)) * (4 * Real.log (n : ℝ) + 5)) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / 2) hα).real
      {G : SimpleGraph (Fin n) | ¬ UnivPairs (evalRel relPredH1Two G) M} ≤
      Real.exp (-(1 : ℝ) / 32 * (mV2 n : ℝ)) +
      (n : ℝ) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
      (n : ℝ) ^ (-3 : ℝ) +
      (n : ℝ) ^ (-18 : ℝ) +
      (n : ℝ) ^ 2 * Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
      (n : ℝ) ^ 2 * Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
      ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M *
        ((2 * (M : ℝ)) * Real.exp (-(1 : ℝ) / 100 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
         (M : ℝ) * Real.exp (-(1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
         (M : ℝ) * Real.exp (-(1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
         Real.exp (-(1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-281 * (M : ℝ)))) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / 2) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  let Fof (g : Fin M → Option (Fin n × Fin n)) : Finset (Sym2 (Fin n)) :=
    Finset.univ.biUnion fun i => match g i with
      | none => ∅
      | some xy => {s(xy.1, xy.2)}
  have hFof_card : ∀ g, (Fof g).card ≤ M := by
    intro g
    calc (Fof g).card
      _ ≤ ∑ i : Fin M, (match g i with | none => (∅ : Finset (Sym2 (Fin n))) | some xy => {s(xy.1, xy.2)}).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin M, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          cases g i <;> simp
      _ = M := by simp
  have hFof_surj : ∀ F : Finset (Sym2 (Fin n)), F.card ≤ M → ∃ g, Fof g = F := by
    intro F hFM
    let eF := F.equivFin
    let g : Fin M → Option (Fin n × Fin n) := fun i =>
      if h : i.val < F.card then
        let a := (eF.symm ⟨i.val, h⟩).val
        some (a.out.1, a.out.2)
      else none
    refine ⟨g, ?_⟩
    ext e
    simp only [Fof, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [g] at hi
      split_ifs at hi with h
      · simp only [Finset.mem_singleton] at hi
        have hout : s(((eF.symm ⟨i.val, h⟩).val).out.1, ((eF.symm ⟨i.val, h⟩).val).out.2) = (eF.symm ⟨i.val, h⟩).val :=
          Quot.out_eq _
        rw [hi, hout]
        exact (eF.symm ⟨i.val, h⟩).property
      · simp at hi
    · intro he
      let j := eF ⟨e, he⟩
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hFM⟩, ?_⟩
      dsimp only [g]
      rw [dite_eq_left j.isLt]
      simp only [Finset.mem_singleton]
      have hsymm : (eF.symm ⟨j.val, j.isLt⟩).val = e := congrArg Subtype.val (eF.symm_apply_apply ⟨e, he⟩)
      have hout : s(((eF.symm ⟨j.val, j.isLt⟩).val).out.1, ((eF.symm ⟨j.val, j.isLt⟩).val).out.2) = (eF.symm ⟨j.val, j.isLt⟩).val :=
        Quot.out_eq _
      exact (hout.trans hsymm).symm
  let fof (g : Fin M → Option (Fin n × Fin n)) (b : Fin M → Bool) (e : Sym2 (Fin n)) : Bool :=
    if h : ∃ i : Fin M, g i ≠ none ∧ (match g i with | none => False | some xy => s(xy.1, xy.2) = e)
    then b (Classical.choose h) else false
  let GoodAll (G : SimpleGraph (Fin n)) : Prop :=
    GoodIsoV2 n G ∧ GoodDegAll2 n G ∧ GoodDegV2 n G ∧ GoodCommon2 n G ∧ GoodXYEdges2 n G ∧ GoodXYTri2 n G
  let BadPair (g : Fin M → Option (Fin n × Fin n)) (b : Fin M → Bool) : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) |
      GoodAll G ∧ (Fof g ⊆ allEdges n) ∧
      ¬ ∃ v : Fin n, ∀ x y : Fin n, s(x, y) ∈ Fof g → (evalRel relPredH1Two G ![] v x y ↔ fof g b s(x, y) = true)}
  have hcov : {G : SimpleGraph (Fin n) | ¬ UnivPairs (evalRel relPredH1Two G) M} ⊆
      {G : SimpleGraph (Fin n) | ¬ GoodAll G} ∪
      ⋃ g : Fin M → Option (Fin n × Fin n), ⋃ b : Fin M → Bool, BadPair g b := by
    intro G hG
    by_cases hGA : GoodAll G
    · refine Or.inr ?_
      simp only [UnivPairs, not_forall] at hG
      obtain ⟨r, _, F, hFM, hFnd, _, f, hnoV⟩ := hG
      have hr_eq : r = ![] := by ext i; exact Fin.elim0 i
      subst hr_eq
      obtain ⟨g, rfl⟩ := hFof_surj F hFM
      have hF_edges : Fof g ⊆ allEdges n := fun e he => mem_allEdges.mpr (hFnd e he)
      let b : Fin M → Bool := fun i => match g i with | none => false | some xy => f s(xy.1, xy.2)
      refine Set.mem_iUnion.mpr ⟨g, Set.mem_iUnion.mpr ⟨b, hGA, hF_edges, ?_⟩⟩
      intro ⟨v, hv⟩
      apply hnoV
      refine ⟨v, fun x y hxy => ?_⟩
      have hf_eq : fof g b s(x, y) = f s(x, y) := by
        have hex : ∃ i : Fin M, g i ≠ none ∧ (match g i with | none => False | some pq => s(pq.1, pq.2) = s(x, y)) := by
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hxy
          cases hgi : g i with
          | none => rw [hgi] at hi; simp at hi
          | some pq =>
            rw [hgi] at hi; simp only [Finset.mem_singleton] at hi
            exact ⟨i, by rw [hgi]; simp, by rw [hgi]; exact hi.symm⟩
        dsimp only [fof]
        rw [dite_eq_left hex]
        have hspec := Classical.choose_spec hex
        set i0 := Classical.choose hex
        dsimp only [b]
        cases hgi : g i0 with
        | none => exact absurd hgi hspec.1
        | some pq =>
          have heq : s(pq.1, pq.2) = s(x, y) := by rw [hgi] at hspec; exact hspec.2
          simp only [heq]
      rw [← hf_eq]; exact hv x y hxy
    · exact Or.inl hGA
  -- Bound P(BadPair g b) for each (g, b)
  have hBad_le : ∀ g b,
      (SimpleGraph.binomialRandom (Fin n) p).real (BadPair g b) ≤
        (2 * (M : ℝ)) * Real.exp (-(1 : ℝ) / 100 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
        (M : ℝ) * Real.exp (-(1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
        (M : ℝ) * Real.exp (-(1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
        Real.exp (-(1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-281 * (M : ℝ))) := by
    intro g b
    set F := Fof g
    by_cases hFe : F ⊆ allEdges n
    · have hFM : F.card ≤ M := hFof_card g
      have hVF_le : ((suppVerts2 F).card : ℝ) ≤ 2 * (M : ℝ) := by
        exact_mod_cast (card_suppVerts2_le F).trans (Nat.mul_le_mul_left 2 hFM)
      have hVF_s : ((suppVerts2 F).card : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_right hVF_le (by positivity)).trans hVF_small
      have hW1_s : (1 : ℝ) / 3 * (n : ℝ) ≤ ((W1set2 n \ suppVerts2 F).card : ℝ) := by
        have h1 : ((W1set2 n).card : ℝ) - ((suppVerts2 F).card : ℝ) ≤ ((W1set2 n \ suppVerts2 F).card : ℝ) := by
          have hnat : (W1set2 n).card ≤ (W1set2 n \ suppVerts2 F).card + (suppVerts2 F).card := by
            calc (W1set2 n).card ≤ ((W1set2 n \ suppVerts2 F) ∪ suppVerts2 F).card :=
                  Finset.card_le_card (by intro w hw; by_cases h : w ∈ suppVerts2 F <;> simp [hw, h])
              _ ≤ _ := Finset.card_union_le _ _
          have : ((W1set2 n).card : ℝ) ≤ ((W1set2 n \ suppVerts2 F).card : ℝ) + ((suppVerts2 F).card : ℝ) := by exact_mod_cast hnat
          linarith
        linarith
      have hW2_s : (1 : ℝ) / 4 * (n : ℝ) ≤
          ((W2set2 n).card : ℝ) - ((suppVerts2 F).card : ℝ) * (1 + 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
        have hpos : (0 : ℝ) ≤ 1 + 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
        nlinarith
      have h_err_s : (2 * (20 * Real.log (n : ℝ) + 4) + (1 : ℝ) / 64 +
            (F.card : ℝ) * (4 * (20 * Real.log (n : ℝ) + 4) + 72)) *
            (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 1 / 2 := by
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        have hF_r : (F.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hFM
        have hle1 : 2 * (20 * Real.log (n : ℝ) + 4) + (1 : ℝ) / 64 +
              (F.card : ℝ) * (4 * (20 * Real.log (n : ℝ) + 4) + 72) ≤
            2 * (20 * Real.log (n : ℝ) + 4) + (1 : ℝ) / 64 +
              (M : ℝ) * (4 * (20 * Real.log (n : ℝ) + 4) + 72) := by nlinarith
        exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans h_err_small
      have hIso_s : (1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
          (mV2 n : ℝ) / 2 - ((suppVerts2 F).card : ℝ) * (4 * Real.log (n : ℝ) + 5) := by
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        nlinarith
      let S1 := ⋃ z ∈ suppVerts2 F,
        {G : SimpleGraph (Fin n) | ((privN1 F z (edgeFinset n G)).card : ℝ) ≤ (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2)}
      let S2 := ⋃ e ∈ F,
        {G : SimpleGraph (Fin n) |
          (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privN1 F e.out.1 (edgeFinset n G)).card : ℝ) ∧
          (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privN1 F e.out.2 (edgeFinset n G)).card : ℝ) ∧
          ((privEdges1 F e.out.1 e.out.2 (edgeFinset n G)).card : ℝ) ≤ (1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2)}
      let S3 := ⋃ e ∈ F,
        {G : SimpleGraph (Fin n) |
          GoodDegAll2 n G ∧ GoodCommon2 n G ∧ GoodXYEdges2 n G ∧
          (1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privEdges1 F e.out.1 e.out.2 (edgeFinset n G)).card : ℝ) ∧
          ((privTriWitnesses2 F s(e.out.1, e.out.2) (edgeFinset n G)).card : ℝ) ≤ (1 : ℝ) / 2048 * (n : ℝ) ^ ((1 : ℝ) / 2)}
      let S4 := {G : SimpleGraph (Fin n) |
        GoodIsoV2 n G ∧ GoodDegV2 n G ∧ GoodXYTri2 n G ∧
        (∀ e ∈ F, (1 : ℝ) / 2048 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privTriWitnesses2 F e (edgeFinset n G)).card : ℝ)) ∧
        ¬ ∃ v : Fin n, ∀ x y : Fin n, s(x, y) ∈ F → (evalRel relPredH1Two G ![] v x y ↔ fof g b s(x, y) = true)}
      have hsub_4 : BadPair g b ⊆ S1 ∪ S2 ∪ S3 ∪ S4 := by
        intro G ⟨⟨hIso, hDegA, hDegV, hCom, hXYE, hXYT⟩, _, hNoV⟩
        by_cases h4 : ∀ e ∈ F, (1 : ℝ) / 2048 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privTriWitnesses2 F e (edgeFinset n G)).card : ℝ)
        · exact Or.inr ⟨hIso, hDegV, hXYT, h4, hNoV⟩
        · push Not at h4
          obtain ⟨e, heF, hlt4⟩ := h4
          by_cases h3 : (1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privEdges1 F e.out.1 e.out.2 (edgeFinset n G)).card : ℝ)
          · refine Or.inl (Or.inr (Set.mem_biUnion heF ⟨hDegA, hCom, hXYE, h3, ?_⟩))
            have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
            rw [hout]; exact le_of_lt hlt4
          · push Not at h3
            by_cases h2 : (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privN1 F e.out.1 (edgeFinset n G)).card : ℝ) ∧
                (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privN1 F e.out.2 (edgeFinset n G)).card : ℝ)
            · exact Or.inl (Or.inl (Or.inr (Set.mem_biUnion heF ⟨h2.1, h2.2, le_of_lt h3⟩)))
            · have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
              have he1 : e.out.1 ∈ suppVerts2 F := by
                simp only [suppVerts2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨e, heF, Eq.mp (congrArg (e.out.1 ∈ ·) hout) (Sym2.mem_mk_left _ _)⟩
              have he2 : e.out.2 ∈ suppVerts2 F := by
                simp only [suppVerts2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨e, heF, Eq.mp (congrArg (e.out.2 ∈ ·) hout) (Sym2.mem_mk_right _ _)⟩
              push Not at h2
              by_cases h2a : (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privN1 F e.out.1 (edgeFinset n G)).card : ℝ)
              · exact Or.inl (Or.inl (Or.inl (Set.mem_biUnion he2 (le_of_lt (h2 h2a)))))
              · exact Or.inl (Or.inl (Or.inl (Set.mem_biUnion he1 (le_of_lt (lt_of_not_ge h2a)))))
      have hS1 : (SimpleGraph.binomialRandom (Fin n) p).real S1 ≤
          (2 * (M : ℝ)) * Real.exp (-(1 : ℝ) / 100 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
        have ha := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _)
          (measure_biUnion_finset_le (suppVerts2 F) (fun z =>
            {G : SimpleGraph (Fin n) | ((privN1 F z (edgeFinset n G)).card : ℝ) ≤ (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2)}))
        rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at ha
        calc (SimpleGraph.binomialRandom (Fin n) p).real S1
          _ ≤ ∑ z ∈ suppVerts2 F, (SimpleGraph.binomialRandom (Fin n) p).real
                {G : SimpleGraph (Fin n) | ((privN1 F z (edgeFinset n G)).card : ℝ) ≤ (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2)} := ha
          _ ≤ ∑ _z ∈ suppVerts2 F, Real.exp (-(1 : ℝ) / 100 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
              Finset.sum_le_sum fun z hz => prob_privN1_small_le (by omega) hα F z hz hVF_s hW1_s
          _ = ((suppVerts2 F).card : ℝ) * Real.exp (-(1 : ℝ) / 100 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (M : ℝ)) * Real.exp (-(1 : ℝ) / 100 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right hVF_le (Real.exp_nonneg _)
      have hS2 : (SimpleGraph.binomialRandom (Fin n) p).real S2 ≤
          (M : ℝ) * Real.exp (-(1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
        have ha := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _)
          (measure_biUnion_finset_le F (fun e =>
            {G : SimpleGraph (Fin n) |
              (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privN1 F e.out.1 (edgeFinset n G)).card : ℝ) ∧
              (1 : ℝ) / 8 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privN1 F e.out.2 (edgeFinset n G)).card : ℝ) ∧
              ((privEdges1 F e.out.1 e.out.2 (edgeFinset n G)).card : ℝ) ≤ (1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2)}))
        rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at ha
        calc (SimpleGraph.binomialRandom (Fin n) p).real S2
          _ ≤ ∑ e ∈ F, _ := ha
          _ ≤ ∑ _e ∈ F, Real.exp (-(1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
              refine Finset.sum_le_sum fun e he => ?_
              have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
              have hne : e.out.1 ≠ e.out.2 := by
                have := mem_allEdges.mp (hFe he)
                rw [← hout, Sym2.mk_isDiag_iff] at this; exact this
              have he1 : e.out.1 ∈ suppVerts2 F := by
                simp only [suppVerts2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨e, he, Eq.mp (congrArg (e.out.1 ∈ ·) hout) (Sym2.mem_mk_left _ _)⟩
              have he2 : e.out.2 ∈ suppVerts2 F := by
                simp only [suppVerts2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨e, he, Eq.mp (congrArg (e.out.2 ∈ ·) hout) (Sym2.mem_mk_right _ _)⟩
              exact prob_privEdges1_small_le (by omega) hα F hne he1 he2
          _ = (F.card : ℝ) * Real.exp (-(1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (M : ℝ) * Real.exp (-(1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hFM) (Real.exp_nonneg _)
      have hS3 : (SimpleGraph.binomialRandom (Fin n) p).real S3 ≤
          (M : ℝ) * Real.exp (-(1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
        have ha := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _)
          (measure_biUnion_finset_le F (fun e =>
            {G : SimpleGraph (Fin n) |
              GoodDegAll2 n G ∧ GoodCommon2 n G ∧ GoodXYEdges2 n G ∧
              (1 : ℝ) / 128 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((privEdges1 F e.out.1 e.out.2 (edgeFinset n G)).card : ℝ) ∧
              ((privTriWitnesses2 F s(e.out.1, e.out.2) (edgeFinset n G)).card : ℝ) ≤ (1 : ℝ) / 2048 * (n : ℝ) ^ ((1 : ℝ) / 2)}))
        rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at ha
        calc (SimpleGraph.binomialRandom (Fin n) p).real S3
          _ ≤ ∑ e ∈ F, _ := ha
          _ ≤ ∑ _e ∈ F, Real.exp (-(1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
              refine Finset.sum_le_sum fun e he => ?_
              have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
              have hne : e.out.1 ≠ e.out.2 := by
                have := mem_allEdges.mp (hFe he)
                rw [← hout, Sym2.mk_isDiag_iff] at this; exact this
              have hmem : s(e.out.1, e.out.2) ∈ F := by rwa [hout]
              exact prob_privTri_cond_small_le hn hα F hFe e.out.1 e.out.2 hne hmem hW2_s h_err_s
          _ = (F.card : ℝ) * Real.exp (-(1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (M : ℝ) * Real.exp (-(1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hFM) (Real.exp_nonneg _)
      have hS4 : (SimpleGraph.binomialRandom (Fin n) p).real S4 ≤
          Real.exp (-(1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-281 * (M : ℝ))) := by
        refine (prob_pair_cond_fail_two_le (by omega) hα F hFe (fof g b) hIso_s).trans ?_
        apply Real.exp_le_exp.mpr
        have hF_r : (F.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hFM
        have hexp_le : Real.exp (-281 * (M : ℝ)) ≤ Real.exp (-281 * (F.card : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hsq_nn : 0 ≤ (1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
        nlinarith
      have h1 := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsub_4)
      rw [← measureReal_def, ← measureReal_def] at h1
      have h2 := measureReal_union_le p (S1 ∪ S2 ∪ S3) S4
      have h3 := measureReal_union_le p (S1 ∪ S2) S3
      have h4 := measureReal_union_le p S1 S2
      linarith
    · have hempty : BadPair g b = ∅ := by
        ext G; simp only [BadPair, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; exact hFe h.2.1
      rw [hempty, measureReal_empty]
      positivity
  -- Bound P(¬ GoodAll)
  have hGoodAll : (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | ¬ GoodAll G} ≤
      Real.exp (-(1 : ℝ) / 32 * (mV2 n : ℝ)) +
      (n : ℝ) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
      (n : ℝ) ^ (-3 : ℝ) + (n : ℝ) ^ (-18 : ℝ) +
      (n : ℝ) ^ 2 * Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
      (n : ℝ) ^ 2 * Real.exp (-8 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
    have hsubG : {G : SimpleGraph (Fin n) | ¬ GoodAll G} ⊆
        {G | ¬ GoodIsoV2 n G} ∪ {G | ¬ GoodDegAll2 n G} ∪ {G | ¬ GoodDegV2 n G} ∪
        {G | ¬ GoodCommon2 n G} ∪ {G | GoodDegAll2 n G ∧ ¬ GoodXYEdges2 n G} ∪
        {G | GoodDegAll2 n G ∧ GoodXYEdges2 n G ∧ ¬ GoodXYTri2 n G} := by
      intro G hG
      by_cases h1 : GoodIsoV2 n G
      · by_cases h2 : GoodDegAll2 n G
        · by_cases h3 : GoodDegV2 n G
          · by_cases h4 : GoodCommon2 n G
            · by_cases h5 : GoodXYEdges2 n G
              · by_cases h6 : GoodXYTri2 n G
                · exact absurd ⟨h1, h2, h3, h4, h5, h6⟩ hG
                · exact Or.inr ⟨h2, h5, h6⟩
              · exact Or.inl (Or.inr ⟨h2, h5⟩)
            · exact Or.inl (Or.inl (Or.inr h4))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    have hm := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hsubG)
    rw [← measureReal_def, ← measureReal_def] at hm
    have u1 := measureReal_union_le p ({G | ¬ GoodIsoV2 n G} ∪ {G | ¬ GoodDegAll2 n G} ∪ {G | ¬ GoodDegV2 n G} ∪ {G | ¬ GoodCommon2 n G} ∪ {G | GoodDegAll2 n G ∧ ¬ GoodXYEdges2 n G}) {G | GoodDegAll2 n G ∧ GoodXYEdges2 n G ∧ ¬ GoodXYTri2 n G}
    have u2 := measureReal_union_le p ({G | ¬ GoodIsoV2 n G} ∪ {G | ¬ GoodDegAll2 n G} ∪ {G | ¬ GoodDegV2 n G} ∪ {G | ¬ GoodCommon2 n G}) {G | GoodDegAll2 n G ∧ ¬ GoodXYEdges2 n G}
    have u3 := measureReal_union_le p ({G | ¬ GoodIsoV2 n G} ∪ {G | ¬ GoodDegAll2 n G} ∪ {G | ¬ GoodDegV2 n G}) {G | ¬ GoodCommon2 n G}
    have u4 := measureReal_union_le p ({G | ¬ GoodIsoV2 n G} ∪ {G | ¬ GoodDegAll2 n G}) {G | ¬ GoodDegV2 n G}
    have u5 := measureReal_union_le p {G | ¬ GoodIsoV2 n G} {G | ¬ GoodDegAll2 n G}
    have b1 := prob_not_GoodIsoV2_le (n := n) (by omega) hα
    have b2 := prob_not_GoodDegAll2_le (n := n) (by omega) hα
    have b3 := prob_not_GoodDegV2_le (n := n) (by omega) hα
    have b4 := prob_not_GoodCommon2_le (n := n) (by omega) hα
    have b5 := prob_not_GoodXYEdges2_le (n := n) (by omega) hα
    have b6 := prob_not_GoodXYTri2_le (n := n) (by omega) hα
    change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _ at b1 b2 b3 b4 b5 b6
    linarith
  -- Final union bound over (g, b)
  have hUnion : (SimpleGraph.binomialRandom (Fin n) p).real
        (⋃ g : Fin M → Option (Fin n × Fin n), ⋃ b : Fin M → Bool, BadPair g b) ≤
      ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M *
        ((2 * (M : ℝ)) * Real.exp (-(1 : ℝ) / 100 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
         (M : ℝ) * Real.exp (-(1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
         (M : ℝ) * Real.exp (-(1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
         Real.exp (-(1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-281 * (M : ℝ)))) := by
    have heq_u : (⋃ g : Fin M → Option (Fin n × Fin n), ⋃ b : Fin M → Bool, BadPair g b) =
        ⋃ g ∈ (Finset.univ : Finset (Fin M → Option (Fin n × Fin n))),
          ⋃ b ∈ (Finset.univ : Finset (Fin M → Bool)), BadPair g b := by
      ext G; simp
    rw [heq_u]
    have ha := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _)
      (measure_biUnion_finset_le Finset.univ (fun g => ⋃ b ∈ (Finset.univ : Finset (Fin M → Bool)), BadPair g b))
    rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at ha
    have hstep : ∑ g : Fin M → Option (Fin n × Fin n),
          (SimpleGraph.binomialRandom (Fin n) p).real (⋃ b ∈ (Finset.univ : Finset (Fin M → Bool)), BadPair g b) ≤
        ∑ g : Fin M → Option (Fin n × Fin n), ∑ b : Fin M → Bool,
          (SimpleGraph.binomialRandom (Fin n) p).real (BadPair g b) := by
      refine Finset.sum_le_sum fun g _ => ?_
      have hb := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _)
        (measure_biUnion_finset_le Finset.univ (fun b => BadPair g b))
      rwa [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at hb
    refine (ha.trans hstep).trans ?_
    calc ∑ g : Fin M → Option (Fin n × Fin n), ∑ b : Fin M → Bool,
          (SimpleGraph.binomialRandom (Fin n) p).real (BadPair g b)
      _ ≤ ∑ _g : Fin M → Option (Fin n × Fin n), ∑ _b : Fin M → Bool,
            ((2 * (M : ℝ)) * Real.exp (-(1 : ℝ) / 100 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
             (M : ℝ) * Real.exp (-(1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
             (M : ℝ) * Real.exp (-(1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
             Real.exp (-(1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-281 * (M : ℝ)))) :=
          Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun b _ => hBad_le g b
      _ = ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M *
            ((2 * (M : ℝ)) * Real.exp (-(1 : ℝ) / 100 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
             (M : ℝ) * Real.exp (-(1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
             (M : ℝ) * Real.exp (-(1 : ℝ) / 20000 * (n : ℝ) ^ ((1 : ℝ) / 2)) +
             Real.exp (-(1 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-281 * (M : ℝ)))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
            Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  have hm := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _) (measure_mono hcov)
  rw [← measureReal_def, ← measureReal_def] at hm
  have hu := measureReal_union_le p {G | ¬ GoodAll G}
    (⋃ g : Fin M → Option (Fin n × Fin n), ⋃ b : Fin M → Bool, BadPair g b)
  linarith

end ShelahSpencerZeroOneLaw.H1UnivTwo
