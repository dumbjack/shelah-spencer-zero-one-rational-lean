module

public import Mathlib
public import Solution.ProbBounds
public import Solution.LogicTower
public import Solution.H1
public import Solution.H1Main

/-!
# `UnivPairs` Probability Bound for `H1` (`q ≥ 3`)

Defines the first-order relation `relPredH1Ge3 q` for `q ≥ 3`:
`S_q(r; v, x, y) :≡ ∃ w, w ~ v ∧ w ~ x ∧ w ~ y ∧ ∀ i : Fin (q - 3), w ~ r i`
and proves that `UnivPairs (evalRel (relPredH1Ge3 q) G) M` fails with exponentially
small probability under `G(n, n^{-1/q})`.
-/

@[expose] public section

open FirstOrder Filter MeasureTheory Finset unitInterval
open scoped Classical

namespace ShelahSpencerZeroOneLaw.H1UnivGe3

open ShelahSpencerZeroOneLaw.H1
open ShelahSpencerZeroOneLaw.LogicTower
open ShelahSpencerZeroOneLaw.H1Main

/-! ## Part 1: The First-Order Formula `relPredH1Ge3` -/

/-- `relPredH1Ge3 q` (`k_r = q - 3`):
`evalRel (relPredH1Ge3 q) G r v x y ↔ ∃ w, G.Adj w v ∧ G.Adj w x ∧ G.Adj w y ∧ ∀ i, G.Adj w (r i)`. -/
def relPredH1Ge3 (q : ℕ) : DefPred ((q - 3) + 3) :=
  let kr := q - 3
  let iv : Fin (kr + 3 + 1) := (Fin.last kr).castSucc.castSucc.castSucc
  let ix : Fin (kr + 3 + 1) := (Fin.last (kr + 1)).castSucc.castSucc
  let iy : Fin (kr + 3 + 1) := (Fin.last (kr + 2)).castSucc
  let iw : Fin (kr + 3 + 1) := Fin.last (kr + 3)
  let body : DefPred (kr + 3 + 1) :=
    ((DefPred.adj iw iv).and ((DefPred.adj iw ix).and (DefPred.adj iw iy))).and
      (DefPred.finAnd (m := kr) fun i => DefPred.adj iw i.castSucc.castSucc.castSucc.castSucc)
  body.ex.ofEquiv
    (fun _ G xs =>
      ∃ w, G.Adj w (xs (Fin.last kr).castSucc.castSucc) ∧
        G.Adj w (xs (Fin.last (kr + 1)).castSucc) ∧
        G.Adj w (xs (Fin.last (kr + 2))) ∧
        ∀ i : Fin kr, G.Adj w (xs i.castSucc.castSucc.castSucc))
    (by
      intro n G xs
      dsimp only [body, iv, ix, iy, iw, DefPred.ex, DefPred.and, DefPred.adj, DefPred.finAnd]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, and_assoc])

lemma evalRel_relPredH1Ge3 {q n : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin (q - 3) → Fin n) (v x y : Fin n) :
    evalRel (relPredH1Ge3 q) G r v x y ↔
      ∃ w : Fin n, G.Adj w v ∧ G.Adj w x ∧ G.Adj w y ∧ ∀ i : Fin (q - 3), G.Adj w (r i) := by
  simp only [evalRel, relPredH1Ge3, DefPred.ofEquiv_pred, Fin.snoc_last, Fin.snoc_castSucc]

/-! ## Part 2: Elementary Probability & Real Inequalities -/

lemma sparseProbability_pow_pred {q n : ℕ}
    (hα : (0 : ℝ) < (1 : ℝ) / (q : ℝ)) :
    ((ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / (q : ℝ)) hα : ℝ)) ^ (q - 1) =
      (n : ℝ) ^ (-((q - 1 : ℕ) : ℝ) / (q : ℝ)) := by
  change ((n : ℝ) ^ (-((1 : ℝ) / (q : ℝ)))) ^ (q - 1) = _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
  congr 1
  ring

lemma n_mul_rpow_pred {q n : ℕ} (hq : 3 ≤ q) (hn : 1 ≤ n) :
    (n : ℝ) * (n : ℝ) ^ (-((q - 1 : ℕ) : ℝ) / (q : ℝ)) = (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add hnpos]
  congr 1
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by simpa using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ q))
  rw [hsub]
  field_simp [hq0]
  ring

lemma half_mul_rpow_pred_le_one {q n : ℕ} (hq : 3 ≤ q) (hn : 1 ≤ n) :
    (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-((q - 1 : ℕ) : ℝ) / (q : ℝ)) ≤ 1 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [← Real.rpow_add hnpos]
  refine Real.rpow_le_one_of_one_le_of_nonpos hn1 ?_
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by simpa using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ q))
  rw [hsub]
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [show (1 : ℝ) / 2 + -((q : ℝ) - 1) / (q : ℝ) =
      (2 - (q : ℝ)) / (2 * (q : ℝ)) by field_simp [hqpos.ne']; ring]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

lemma one_sub_pow_ge_one_sub_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 1 - ((k : ℝ) + 1) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      have : (k : ℝ) * x * x ≥ 0 := by positivity
      nlinarith
    linarith

lemma one_sub_ge_exp_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  -- Since `1 + 2x ≤ exp (2x)` and `(1 - x)(1 + 2x) = 1 + x - 2x^2 ≥ 1` for `0 ≤ x ≤ 1/2`.
  have h1 := Real.add_one_le_exp (2 * x)
  have hpos1 : 0 < 1 + 2 * x := by linarith
  have hexp_pos : 0 < Real.exp (2 * x) := Real.exp_pos _
  have hinv : Real.exp (-2 * x) ≤ (1 + 2 * x)⁻¹ := by
    rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
    exact (inv_le_inv₀ hexp_pos hpos1).mpr (by linarith)
  have h2 : (1 + 2 * x)⁻¹ ≤ 1 - x := by
    rw [inv_le_iff_one_le_mul₀ hpos1]
    nlinarith
  linarith

lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hg0 : 0 ≤ g a := (hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)) hg0

lemma measureReal_union_le {n : ℕ} (p : unitInterval) (A B : Set (SimpleGraph (Fin n))) :
    (SimpleGraph.binomialRandom (Fin n) p).real (A ∪ B) ≤
      (SimpleGraph.binomialRandom (Fin n) p).real A +
      (SimpleGraph.binomialRandom (Fin n) p).real B := by
  rw [measureReal_def, measureReal_def, measureReal_def]
  calc ((SimpleGraph.binomialRandom (Fin n) p) (A ∪ B)).toReal
    _ ≤ ((SimpleGraph.binomialRandom (Fin n) p) A +
         (SimpleGraph.binomialRandom (Fin n) p) B).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
          (measure_union_le A B)
    _ = ((SimpleGraph.binomialRandom (Fin n) p) A).toReal +
        ((SimpleGraph.binomialRandom (Fin n) p) B).toReal :=
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)

lemma measureReal_biUnion_finset_le {ι : Type*} {n : ℕ} (p : unitInterval)
    (s : Finset ι) (f : ι → Set (SimpleGraph (Fin n))) :
    (SimpleGraph.binomialRandom (Fin n) p).real (⋃ i ∈ s, f i) ≤
      ∑ i ∈ s, (SimpleGraph.binomialRandom (Fin n) p).real (f i) := by
  rw [measureReal_def]
  calc ((SimpleGraph.binomialRandom (Fin n) p) (⋃ i ∈ s, f i)).toReal
    _ ≤ (∑ i ∈ s, (SimpleGraph.binomialRandom (Fin n) p) (f i)).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)
          (measure_biUnion_finset_le s f)
    _ = ∑ i ∈ s, (SimpleGraph.binomialRandom (Fin n) p).real (f i) := by
        rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]; rfl

lemma measureReal_compl_eq {n : ℕ} (p : unitInterval) (A : Set (SimpleGraph (Fin n))) :
    (SimpleGraph.binomialRandom (Fin n) p).real Aᶜ =
      1 - (SimpleGraph.binomialRandom (Fin n) p).real A := by
  have hm1 : (SimpleGraph.binomialRandom (Fin n) p) A +
      (SimpleGraph.binomialRandom (Fin n) p) Aᶜ = 1 := by
    rw [measure_add_measure_compl (Prob.measurableSet_of_fin n _)]
    simp
  have hreal := congrArg ENNReal.toReal hm1
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
  rw [measureReal_def, measureReal_def]
  linarith

/-! ## Part 3: The Fixed Vertex Split `V_set n` / `W_set n` and Three Global Events -/

/-- Fixed first `⌊n^{1/2}⌋` vertices of `Fin n`. -/
noncomputable def mV (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 2))

noncomputable def Vset (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => v.val < mV n)

noncomputable def Wset (n : ℕ) : Finset (Fin n) :=
  Finset.univ \ Vset n

lemma card_Vset_le (n : ℕ) : ((Vset n).card : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
  have hcard : (Vset n).card ≤ mV n := by
    let f : Fin (Vset n).card → Fin (mV n) := fun i =>
      ⟨((Vset n).equivFin.symm i).val.val,
        (Finset.mem_filter.mp ((Vset n).equivFin.symm i).2).2⟩
    have hfinj : Function.Injective f := by
      intro i j hij
      have h1 : ((Vset n).equivFin.symm i).val = ((Vset n).equivFin.symm j).val :=
        Fin.ext (by simpa [f] using congrArg Fin.val hij)
      exact (Vset n).equivFin.symm.injective (Subtype.ext h1)
    simpa using Fintype.card_le_of_injective f hfinj
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))

lemma card_Vset_eq {n : ℕ} (hn : 1 ≤ n) : (Vset n).card = mV n := by
  have hm_le : mV n ≤ n := by
    have h1 : (mV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
    exact_mod_cast h1.trans h2
  let f : Fin (mV n) → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hm_le⟩
  have hVeq : Vset n = Finset.univ.image f := by
    ext v
    simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · intro hv; exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩; exact i.isLt
  rw [hVeq, Finset.card_image_of_injective]
  · simp
  · intro i j h; exact Fin.ext (by simpa [f] using congrArg Fin.val h)

/-- Global Event 1: Every vertex `u` has at most `4 * n^{1/2 - 1/q} + 4 * log n` neighbors in `Vset n`. -/
def GoodDegV (q n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u : Fin n, ((Vset n).filter (fun v => G.Adj u v)).card ≤
    4 * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / (q : ℝ)) + 4 * Real.log (n : ℝ)

lemma prob_not_GoodDegV_le {q n : ℕ} (hn : 2 ≤ n)
    (hα : (0 : ℝ) < (1 : ℝ) / (q : ℝ)) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / (q : ℝ)) hα).real
      {G : SimpleGraph (Fin n) | ¬ GoodDegV q n G} ≤ (n : ℝ)⁻¹ := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / (q : ℝ)) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  set a : ℝ := 4 * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / (q : ℝ)) + 4 * Real.log (n : ℝ)
  have hsub : {G : SimpleGraph (Fin n) | ¬ GoodDegV q n G} ⊆
      ⋃ u ∈ (Finset.univ : Finset (Fin n)),
        {G : SimpleGraph (Fin n) | a ≤ (((Vset n).filter (fun v => G.Adj u v)).card : ℝ)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, GoodDegV, not_forall, not_le] at hG
    obtain ⟨u, hu⟩ := hG
    exact Set.mem_biUnion (Finset.mem_univ u) (le_of_lt hu)
  have hle : (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | ¬ GoodDegV q n G} ≤
      ∑ u ∈ (Finset.univ : Finset (Fin n)),
        (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | a ≤ (((Vset n).filter (fun v => G.Adj u v)).card : ℝ)} := by
    calc (SimpleGraph.binomialRandom (Fin n) p).real {G | ¬ GoodDegV q n G}
      _ ≤ (SimpleGraph.binomialRandom (Fin n) p).real
            (⋃ u ∈ (Finset.univ : Finset (Fin n)),
              {G | a ≤ (((Vset n).filter (fun v => G.Adj u v)).card : ℝ)}) := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ _ := measureReal_biUnion_finset_le p Finset.univ _
  refine hle.trans ?_
  have hterm : ∀ u ∈ (Finset.univ : Finset (Fin n)),
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | a ≤ (((Vset n).filter (fun v => G.Adj u v)).card : ℝ)} ≤
        (n : ℝ) ^ (-2 : ℝ) := by
    intro u _
    set S : Finset (Fin n) := (Vset n).erase u
    let U : Fin n → Finset (Sym2 (Fin n)) := fun v => {s(u, v)}
    have hU : ∀ v ∈ S, U v ⊆ allEdges n := by
      intro v hv e he
      rw [Finset.mem_singleton] at he; subst he
      rw [mem_allEdges, Sym2.mk_isDiag_iff]
      exact (Finset.mem_erase.mp hv).1.symm
    have hdisj : (S : Set (Fin n)).PairwiseDisjoint U := by
      intro v1 hv1 v2 hv2 hne
      change Disjoint {s(u, v1)} {s(u, v2)}
      rw [Finset.disjoint_singleton]
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne h2
      · exact (Finset.mem_erase.mp hv2).1 h1.symm
    have hfilt : ∀ G : SimpleGraph (Fin n),
        (Vset n).filter (fun v => G.Adj u v) =
          S.filter (fun v => U v ⊆ edgeFinset n G ∩ U v) := by
      intro G; ext v
      simp only [Finset.mem_filter, S, Finset.mem_erase, U, Finset.singleton_subset_iff,
        Finset.mem_inter, Finset.mem_singleton, and_true, mem_edgeFinset]
      constructor
      · rintro ⟨hvV, hadj⟩
        exact ⟨⟨fun h => G.loopless.irrefl u (h ▸ hadj), hvV⟩, hadj⟩
      · rintro ⟨⟨_, hvV⟩, hadj⟩
        exact ⟨hvV, hadj⟩
    have heq_set : {G : SimpleGraph (Fin n) | a ≤ (((Vset n).filter (fun v => G.Adj u v)).card : ℝ)} =
        {G : SimpleGraph (Fin n) |
          a ≤ ((S.filter (fun v => U v ⊆ edgeFinset n G ∩ U v)).card : ℝ)} := by
      ext G; simp [hfilt G]
    rw [heq_set]
    have hchern := binomialRandom_real_chernoff_upper n p S U hU hdisj
      (fun v W => U v ⊆ W) (Real.log 2) a (Real.log_nonneg (by norm_num))
    refine hchern.trans ?_
    have hμ : ∑ v ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | U v ⊆ edgeFinset n G ∩ U v} ≤
        (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / (q : ℝ)) := by
      have h1 : ∀ v ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | U v ⊆ edgeFinset n G ∩ U v} = (p : ℝ) := by
        intro v hv
        have hsub_eq : {G : SimpleGraph (Fin n) | U v ⊆ edgeFinset n G ∩ U v} =
            {G : SimpleGraph (Fin n) | U v ⊆ edgeFinset n G} := by
          ext G; simp [Finset.subset_inter_iff]
        rw [hsub_eq, binomialRandom_real_all_edges n p (U v) (hU v hv)]
        simp [U]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      have hScard : (S.card : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset u (Vset n)))).trans (card_Vset_le n)
      have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      calc (S.card : ℝ) * (p : ℝ)
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) :=
            mul_le_mul_of_nonneg_right hScard (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ = (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / (q : ℝ)) := by
            rw [← Real.rpow_add hnpos, sub_eq_add_neg]
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.rpow_def_of_pos hnpos]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hrpow_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / (q : ℝ)) := by positivity
    dsimp only [a]
    nlinarith
  calc ∑ u ∈ (Finset.univ : Finset (Fin n)), _
    _ ≤ ∑ _u ∈ (Finset.univ : Finset (Fin n)), (n : ℝ) ^ (-2 : ℝ) := Finset.sum_le_sum hterm
    _ = (n : ℝ) * (n : ℝ) ^ (-2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; simp
    _ = (n : ℝ)⁻¹ := by
        have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnpos]
        norm_num [Real.rpow_neg_one]

/-- Global Event 2: Every injective `(q-1)`-tuple `t` has at most `2 * q * log n` common
neighbors inside `Vset n`. -/
def GoodCommonV (q n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ t : Fin (q - 1) → Fin n, Function.Injective t →
    (((Vset n).filter (fun w => ∀ i : Fin (q - 1), G.Adj (t i) w)).card : ℝ) ≤
      2 * (q : ℝ) * Real.log (n : ℝ)

lemma prob_not_GoodCommonV_le {q n : ℕ} (hq : 3 ≤ q) (hn : 2 ≤ n)
    (hα : (0 : ℝ) < (1 : ℝ) / (q : ℝ)) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / (q : ℝ)) hα).real
      {G : SimpleGraph (Fin n) | ¬ GoodCommonV q n G} ≤
      Real.exp 2 * (n : ℝ) ^ (-((q + 1 : ℕ) : ℝ)) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / (q : ℝ)) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  set a : ℝ := 2 * (q : ℝ) * Real.log (n : ℝ)
  have hsub : {G : SimpleGraph (Fin n) | ¬ GoodCommonV q n G} ⊆
      ⋃ t ∈ (Finset.univ : Finset (Fin (q - 1) → Fin n)),
        {G : SimpleGraph (Fin n) | Function.Injective t ∧
          a ≤ (((Vset n).filter (fun w => ∀ i, G.Adj (t i) w)).card : ℝ)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, GoodCommonV, not_forall, not_le] at hG
    obtain ⟨t, ht, hcard⟩ := hG
    exact Set.mem_biUnion (Finset.mem_univ t) ⟨ht, le_of_lt hcard⟩
  have hle : (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | ¬ GoodCommonV q n G} ≤
      ∑ t ∈ (Finset.univ : Finset (Fin (q - 1) → Fin n)),
        (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | Function.Injective t ∧
            a ≤ (((Vset n).filter (fun w => ∀ i, G.Adj (t i) w)).card : ℝ)} := by
    calc (SimpleGraph.binomialRandom (Fin n) p).real {G | ¬ GoodCommonV q n G}
      _ ≤ (SimpleGraph.binomialRandom (Fin n) p).real
            (⋃ t ∈ (Finset.univ : Finset (Fin (q - 1) → Fin n)), _) := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ _ := measureReal_biUnion_finset_le p Finset.univ _
  refine hle.trans ?_
  have hterm : ∀ t ∈ (Finset.univ : Finset (Fin (q - 1) → Fin n)),
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | Function.Injective t ∧
          a ≤ (((Vset n).filter (fun w => ∀ i, G.Adj (t i) w)).card : ℝ)} ≤
        Real.exp (-a + 2) := by
    intro t _
    by_cases ht : Function.Injective t
    · set S : Finset (Fin n) := (Vset n).filter (fun w => ∀ i : Fin (q - 1), t i ≠ w)
      have hU : ∀ w ∈ S, starEdges t w ⊆ allEdges n := fun w hw =>
        starEdges_subset_allEdges t w (Finset.mem_filter.mp hw).2
      have hdisj : (S : Set (Fin n)).PairwiseDisjoint (starEdges t) := by
        intro w1 hw1 w2 hw2 hne
        exact pairwiseDisjoint_starEdges t
          (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2 hne
      have hfilt : ∀ G : SimpleGraph (Fin n),
          (Vset n).filter (fun w => ∀ i, G.Adj (t i) w) =
            S.filter (fun w => starEdges t w ⊆ edgeFinset n G ∩ starEdges t w) := by
        intro G; ext w
        simp only [Finset.mem_filter, S, starEdges_subset_edgeFinset_iff]
        constructor
        · rintro ⟨hwV, hadj⟩
          exact ⟨⟨hwV, fun i heq => G.loopless.irrefl w (heq ▸ hadj i)⟩, hadj⟩
        · rintro ⟨⟨hwV, _⟩, hadj⟩
          exact ⟨hwV, hadj⟩
      have heq_set : {G : SimpleGraph (Fin n) | Function.Injective t ∧
            a ≤ (((Vset n).filter (fun w => ∀ i, G.Adj (t i) w)).card : ℝ)} =
          {G : SimpleGraph (Fin n) |
            a ≤ ((S.filter (fun w => starEdges t w ⊆ edgeFinset n G ∩ starEdges t w)).card : ℝ)} := by
        ext G; simp [ht, hfilt G]
      rw [heq_set]
      have hchern := binomialRandom_real_chernoff_upper n p S (starEdges t) hU hdisj
        (fun w W => starEdges t w ⊆ W) 1 a zero_le_one
      refine hchern.trans ?_
      have hμ : ∑ w ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | starEdges t w ⊆ edgeFinset n G ∩ starEdges t w} ≤ 1 := by
        have h1 : ∀ w ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
            {G : SimpleGraph (Fin n) | starEdges t w ⊆ edgeFinset n G ∩ starEdges t w} =
              (n : ℝ) ^ (-((q - 1 : ℕ) : ℝ) / (q : ℝ)) := by
          intro w hw
          have hsub_eq : {G : SimpleGraph (Fin n) | starEdges t w ⊆ edgeFinset n G ∩ starEdges t w} =
              {G : SimpleGraph (Fin n) | starEdges t w ⊆ edgeFinset n G} := by
            ext G; simp [Finset.subset_inter_iff]
          rw [hsub_eq, binomialRandom_real_all_edges n p (starEdges t w) (hU w hw),
            card_starEdges t ht w (Finset.mem_filter.mp hw).2,
            sparseProbability_pow_pred hα]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        have hScard : (S.card : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
          (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans (card_Vset_le n)
        exact (mul_le_mul_of_nonneg_right hScard (by positivity)).trans
          (half_mul_rpow_pred_le_one hq (by omega))
      refine Real.exp_le_exp.mpr ?_
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hμ_nn : 0 ≤ ∑ w ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | starEdges t w ⊆ edgeFinset n G ∩ starEdges t w} :=
        Finset.sum_nonneg fun _ _ => measureReal_nonneg
      have he_nn : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
      nlinarith
    · have hempty : {G : SimpleGraph (Fin n) | Function.Injective t ∧
          a ≤ (((Vset n).filter (fun w => ∀ i, G.Adj (t i) w)).card : ℝ)} = ∅ := by
        ext G; simp [ht]
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
  calc ∑ t ∈ (Finset.univ : Finset (Fin (q - 1) → Fin n)), _
    _ ≤ ∑ _t ∈ (Finset.univ : Finset (Fin (q - 1) → Fin n)), Real.exp (-a + 2) :=
        Finset.sum_le_sum hterm
    _ = (n : ℝ) ^ (q - 1) * Real.exp (-a + 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    _ = Real.exp 2 * (n : ℝ) ^ (-((q + 1 : ℕ) : ℝ)) := by
        have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [Real.exp_add, Real.rpow_def_of_pos hnpos, ← Real.rpow_natCast (n : ℝ) (q - 1),
          Real.rpow_def_of_pos hnpos, mul_comm (Real.exp (-a)) (Real.exp 2), ← mul_assoc,
          mul_comm _ (Real.exp 2), mul_assoc, ← Real.exp_add]
        congr 2
        have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by simpa using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ q))
        dsimp only [a]
        rw [hsub, Nat.cast_add, Nat.cast_one]
        ring

/-- Global Event 3: Every injective `(q-1)`-tuple `t` has at most `2 * n^{1/q}` total common neighbors. -/
def GoodCommonAll (q n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ t : Fin (q - 1) → Fin n, Function.Injective t →
    ((Finset.univ.filter (fun w => ∀ i : Fin (q - 1), G.Adj (t i) w)).card : ℝ) ≤
      2 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))

lemma prob_not_GoodCommonAll_le {q n : ℕ} (hq : 3 ≤ q) (hn : 1 ≤ n)
    (hα : (0 : ℝ) < (1 : ℝ) / (q : ℝ)) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / (q : ℝ)) hα).real
      {G : SimpleGraph (Fin n) | ¬ GoodCommonAll q n G} ≤
      (n : ℝ) ^ (q - 1) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / (q : ℝ)) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  set a : ℝ := 2 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))
  have hsub : {G : SimpleGraph (Fin n) | ¬ GoodCommonAll q n G} ⊆
      ⋃ t ∈ (Finset.univ : Finset (Fin (q - 1) → Fin n)),
        {G : SimpleGraph (Fin n) | Function.Injective t ∧
          a ≤ ((Finset.univ.filter (fun w => ∀ i, G.Adj (t i) w)).card : ℝ)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, GoodCommonAll, not_forall, not_le] at hG
    obtain ⟨t, ht, hcard⟩ := hG
    exact Set.mem_biUnion (Finset.mem_univ t) ⟨ht, le_of_lt hcard⟩
  have hle : (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | ¬ GoodCommonAll q n G} ≤
      ∑ t ∈ (Finset.univ : Finset (Fin (q - 1) → Fin n)),
        (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | Function.Injective t ∧
            a ≤ ((Finset.univ.filter (fun w => ∀ i, G.Adj (t i) w)).card : ℝ)} := by
    calc (SimpleGraph.binomialRandom (Fin n) p).real {G | ¬ GoodCommonAll q n G}
      _ ≤ (SimpleGraph.binomialRandom (Fin n) p).real
            (⋃ t ∈ (Finset.univ : Finset (Fin (q - 1) → Fin n)), _) := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ _ := measureReal_biUnion_finset_le p Finset.univ _
  refine hle.trans ?_
  have hterm : ∀ t ∈ (Finset.univ : Finset (Fin (q - 1) → Fin n)),
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | Function.Injective t ∧
          a ≤ ((Finset.univ.filter (fun w => ∀ i, G.Adj (t i) w)).card : ℝ)} ≤
        Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
    intro t _
    by_cases ht : Function.Injective t
    · set S : Finset (Fin n) := Finset.univ.filter (fun w => ∀ i : Fin (q - 1), t i ≠ w)
      have hU : ∀ w ∈ S, starEdges t w ⊆ allEdges n := fun w hw =>
        starEdges_subset_allEdges t w (Finset.mem_filter.mp hw).2
      have hdisj : (S : Set (Fin n)).PairwiseDisjoint (starEdges t) := by
        intro w1 hw1 w2 hw2 hne
        exact pairwiseDisjoint_starEdges t
          (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2 hne
      have hfilt : ∀ G : SimpleGraph (Fin n),
          Finset.univ.filter (fun w => ∀ i, G.Adj (t i) w) =
            S.filter (fun w => starEdges t w ⊆ edgeFinset n G ∩ starEdges t w) := by
        intro G; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, starEdges_subset_edgeFinset_iff]
        constructor
        · intro hadj
          exact ⟨fun i heq => G.loopless.irrefl w (heq ▸ hadj i), hadj⟩
        · rintro ⟨_, hadj⟩; exact hadj
      have heq_set : {G : SimpleGraph (Fin n) | Function.Injective t ∧
            a ≤ ((Finset.univ.filter (fun w => ∀ i, G.Adj (t i) w)).card : ℝ)} =
          {G : SimpleGraph (Fin n) |
            a ≤ ((S.filter (fun w => starEdges t w ⊆ edgeFinset n G ∩ starEdges t w)).card : ℝ)} := by
        ext G; simp [ht, hfilt G]
      rw [heq_set]
      have hchern := binomialRandom_real_chernoff_upper n p S (starEdges t) hU hdisj
        (fun w W => starEdges t w ⊆ W) (Real.log 2) a (Real.log_nonneg (by norm_num))
      refine hchern.trans ?_
      have hμ : ∑ w ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | starEdges t w ⊆ edgeFinset n G ∩ starEdges t w} ≤
          (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
        have h1 : ∀ w ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
            {G : SimpleGraph (Fin n) | starEdges t w ⊆ edgeFinset n G ∩ starEdges t w} =
              (n : ℝ) ^ (-((q - 1 : ℕ) : ℝ) / (q : ℝ)) := by
          intro w hw
          have hsub_eq : {G : SimpleGraph (Fin n) | starEdges t w ⊆ edgeFinset n G ∩ starEdges t w} =
              {G : SimpleGraph (Fin n) | starEdges t w ⊆ edgeFinset n G} := by
            ext G; simp [Finset.subset_inter_iff]
          rw [hsub_eq, binomialRandom_real_all_edges n p (starEdges t w) (hU w hw),
            card_starEdges t ht w (Finset.mem_filter.mp hw).2,
            sparseProbability_pow_pred hα]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        have hScard : (S.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ S).trans (by simp)
        calc (S.card : ℝ) * (n : ℝ) ^ (-((q - 1 : ℕ) : ℝ) / (q : ℝ))
          _ ≤ (n : ℝ) * (n : ℝ) ^ (-((q - 1 : ℕ) : ℝ) / (q : ℝ)) :=
              mul_le_mul_of_nonneg_right hScard (by positivity)
          _ = (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := n_mul_rpow_pred hq hn
      refine Real.exp_le_exp.mpr ?_
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      have hlog2 : (5 : ℝ) / 8 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hrpow_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by positivity
      dsimp only [a]
      nlinarith
    · have hempty : {G : SimpleGraph (Fin n) | Function.Injective t ∧
          a ≤ ((Finset.univ.filter (fun w => ∀ i, G.Adj (t i) w)).card : ℝ)} = ∅ := by
        ext G; simp [ht]
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
  calc ∑ t ∈ (Finset.univ : Finset (Fin (q - 1) → Fin n)), _
    _ ≤ ∑ _t ∈ (Finset.univ : Finset (Fin (q - 1) → Fin n)),
          Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := Finset.sum_le_sum hterm
    _ = (n : ℝ) ^ (q - 1) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]

/-! ## Part 4: Per-`(r, F, S)` Private Witnesses and Conditional Matching Failure Bound -/

/-- Vertices appearing in `range r` or in any pair `e ∈ F`. -/
def suppVerts {kr n : ℕ} (r : Fin kr → Fin n) (F : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  (Finset.univ.image r) ∪ F.biUnion (fun e => Finset.univ.filter (fun z => z ∈ e))

lemma card_suppVerts_le {kr n : ℕ} (r : Fin kr → Fin n) (F : Finset (Sym2 (Fin n))) :
    (suppVerts r F).card ≤ kr + 2 * F.card := by
  have h1 : (Finset.univ.image r).card ≤ kr := (Finset.card_image_le).trans (by simp)
  have h2 : (F.biUnion (fun e => Finset.univ.filter (fun z => z ∈ e))).card ≤ 2 * F.card := by
    calc (F.biUnion (fun e => Finset.univ.filter (fun z => z ∈ e))).card
      _ ≤ ∑ e ∈ F, (Finset.univ.filter (fun z => z ∈ e)).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ F, 2 := Finset.sum_le_sum fun e _ => by
          induction e using Sym2.ind with
          | _ x y =>
            have hsub : Finset.univ.filter (fun z : Fin n => z ∈ s(x, y)) ⊆ {x, y} := by
              intro z hz
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at hz
              simp [hz]
            exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      _ = 2 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)

/-- Given a valid `(r, F)` and an edge `e ∈ F`, the `(q-1)`-element vertex set `e ∪ range r`. -/
def reqVerts {kr n : ℕ} (r : Fin kr → Fin n) (e : Sym2 (Fin n)) : Finset (Fin n) :=
  (Finset.univ.image r) ∪ Finset.univ.filter (fun z => z ∈ e)

lemma reqVerts_subset_suppVerts {kr n : ℕ} (r : Fin kr → Fin n)
    (F : Finset (Sym2 (Fin n))) {e : Sym2 (Fin n)} (he : e ∈ F) :
    reqVerts r e ⊆ suppVerts r F := by
  intro z hz
  rcases Finset.mem_union.mp hz with h1 | h2
  · exact Finset.mem_union_left _ h1
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, h2⟩)

lemma card_reqVerts {kr n : ℕ} (r : Fin kr → Fin n) (hr : Function.Injective r)
    (e : Sym2 (Fin n)) (hdiag : ¬ e.IsDiag) (hr_disj : ∀ i : Fin kr, r i ∉ e) :
    (reqVerts r e).card = kr + 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hdiag
    have hfilt : Finset.univ.filter (fun z : Fin n => z ∈ s(x, y)) = {x, y} := by
      ext z; simp [Sym2.mem_iff]
    rw [reqVerts, hfilt, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ hr, Finset.card_pair hxy]; simp
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz1
      exact hr_disj i (by simpa [Sym2.mem_iff] using hz2)

/-- Private witnesses `A_e` in `W' = Wset n \ suppVerts r F` for edge `e ∈ F`, determined
purely by an edge subset `T`. -/
noncomputable def privWitnesses {kr n : ℕ} (r : Fin kr → Fin n) (F : Finset (Sym2 (Fin n)))
    (e : Sym2 (Fin n)) (T : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  (Wset n \ suppVerts r F).filter (fun w =>
    (∀ z ∈ reqVerts r e, s(w, z) ∈ T) ∧
    (∀ z ∈ suppVerts r F \ reqVerts r e, s(w, z) ∉ T))

/-- All witnesses `C_e ∩ W'` in `W' = Wset n \ suppVerts r F` for edge `e ∈ F`, determined
purely by an edge subset `T`. -/
noncomputable def allWitnessesW {kr n : ℕ} (r : Fin kr → Fin n) (F : Finset (Sym2 (Fin n)))
    (e : Sym2 (Fin n)) (T : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  (Wset n \ suppVerts r F).filter (fun w => ∀ z ∈ reqVerts r e, s(w, z) ∈ T)

lemma privWitnesses_subset_allWitnessesW {kr n : ℕ} (r : Fin kr → Fin n)
    (F : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) (T : Finset (Sym2 (Fin n))) :
    privWitnesses r F e T ⊆ allWitnessesW r F e T := by
  intro w hw
  simp only [privWitnesses, allWitnessesW, Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, hw.2.1⟩

lemma privWitnesses_disjoint_allWitnessesW {kr n : ℕ} (r : Fin kr → Fin n)
    (F : Finset (Sym2 (Fin n)))
    (hFdiag : ∀ e ∈ F, ¬ e.IsDiag)
    (hr_disj : ∀ e ∈ F, ∀ i : Fin kr, r i ∉ e)
    {e1 e2 : Sym2 (Fin n)} (he1 : e1 ∈ F) (he2 : e2 ∈ F) (hne : e1 ≠ e2)
    (T : Finset (Sym2 (Fin n))) :
    Disjoint (privWitnesses r F e1 T) (allWitnessesW r F e2 T) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have h1 := (Finset.mem_filter.mp hw1).2
  have h2 := (Finset.mem_filter.mp hw2).2
  -- Since `e1 ≠ e2` and both are non-diagonal, there exists `z ∈ e2` with `z ∉ e1`.
  have hex : ∃ z, z ∈ e2 ∧ z ∉ e1 := by
    have hd2 := hFdiag e2 he2
    induction e1 using Sym2.ind with
    | _ x1 y1 =>
      induction e2 using Sym2.ind with
      | _ x2 y2 =>
        have hxy2 : x2 ≠ y2 := by simpa [Sym2.mk_isDiag_iff] using hd2
        by_contra hall
        push Not at hall
        have hx2 : x2 ∈ s(x1, y1) := hall x2 (Sym2.mem_mk_left x2 y2)
        have hy2 : y2 ∈ s(x1, y1) := hall y2 (Sym2.mem_mk_right x2 y2)
        rw [Sym2.mem_iff] at hx2 hy2
        rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
        · exact hxy2 rfl
        · exact hne rfl
        · exact hne Sym2.eq_swap
        · exact hxy2 rfl
  obtain ⟨z, hz2, hz1⟩ := hex
  have hz_req2 : z ∈ reqVerts r e2 :=
    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2⟩)
  have hz_not_req1 : z ∉ reqVerts r e1 := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hr | he
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact hr_disj e2 he2 i hz2
    · exact hz1 (Finset.mem_filter.mp he).2
  have hz_sdiff : z ∈ suppVerts r F \ reqVerts r e1 :=
    Finset.mem_sdiff.mpr ⟨reqVerts_subset_suppVerts r F he2 hz_req2, hz_not_req1⟩
  exact h1.2 z hz_sdiff (h2 z hz_req2)

/-- Lower tail for `|privWitnesses r F e (edgeFinset n G)|`: for fixed valid `(r, F)` and `e ∈ F`,
if `|suppVerts r F| * p ≤ 1/4` and `|Wset n \ suppVerts r F| ≥ (3/4) * n`, then
`P(|privWitnesses| ≤ (1/4) * n^{1/q}) ≤ exp (-(1/20) * n^{1/q})`. -/
lemma prob_privWitnesses_small_le {q n : ℕ} (hq : 3 ≤ q) (hn : 1 ≤ n)
    (hα : (0 : ℝ) < (1 : ℝ) / (q : ℝ))
    (r : Fin (q - 3) → Fin n) (hr : Function.Injective r)
    (F : Finset (Sym2 (Fin n))) (hFdiag : ∀ e ∈ F, ¬ e.IsDiag)
    (hFr : ∀ e ∈ F, ∀ i : Fin (q - 3), r i ∉ e)
    (e : Sym2 (Fin n)) (he : e ∈ F)
    (hVF_small : ((suppVerts r F).card : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) ≤ 1 / 4)
    (hW_big : (3 : ℝ) / 4 * (n : ℝ) ≤ ((Wset n \ suppVerts r F).card : ℝ)) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / (q : ℝ)) hα).real
      {G : SimpleGraph (Fin n) |
        ((privWitnesses r F e (edgeFinset n G)).card : ℝ) ≤ (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))} ≤
      Real.exp (-(1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / (q : ℝ)) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  set W' := Wset n \ suppVerts r F
  set VF := suppVerts r F
  set Req := reqVerts r e
  let Uw (w : Fin n) : Finset (Sym2 (Fin n)) := VF.image (fun z => s(w, z))
  let ReqE (w : Fin n) : Finset (Sym2 (Fin n)) := Req.image (fun z => s(w, z))
  let NonE (w : Fin n) : Finset (Sym2 (Fin n)) := (VF \ Req).image (fun z => s(w, z))
  have hw_not_VF : ∀ w ∈ W', w ∉ VF := fun w hw => (Finset.mem_sdiff.mp hw).2
  have hUw_sub : ∀ w ∈ W', Uw w ⊆ allEdges n := by
    intro w hw a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    rw [mem_allEdges, Sym2.mk_isDiag_iff]
    exact fun heq => hw_not_VF w hw (heq ▸ hz)
  have hUw_disj : (W' : Set (Fin n)).PairwiseDisjoint Uw := by
    intro w1 hw1 w2 hw2 hne
    change Disjoint (Uw w1) (Uw w2)
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp ha1
    obtain ⟨z2, hz2, heq⟩ := Finset.mem_image.mp ha2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne h1.symm
    · exact hw_not_VF w2 hw2 (h1 ▸ hz1)
  let P (w : Fin n) (T : Finset (Sym2 (Fin n))) : Prop :=
    ReqE w ⊆ T ∧ Disjoint (NonE w) T
  have hfilt : ∀ G : SimpleGraph (Fin n),
      privWitnesses r F e (edgeFinset n G) = W'.filter (fun w => P w (edgeFinset n G ∩ Uw w)) := by
    intro G; ext w
    simp only [privWitnesses, Finset.mem_filter, P, ReqE, NonE, Uw]
    refine and_congr_right fun hw => ?_
    have hReq_sub : Req ⊆ VF := reqVerts_subset_suppVerts r F he
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · intro a ha
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_inter.mpr ⟨h1 z hz, Finset.mem_image_of_mem _ (hReq_sub hz)⟩
      · rw [Finset.disjoint_left]
        intro a ha1 ha2
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha1
        exact h2 z hz (Finset.mem_inter.mp ha2).1
    · rintro ⟨h1, h2⟩
      refine ⟨fun z hz => (Finset.mem_inter.mp (h1 (Finset.mem_image_of_mem _ hz))).1,
        fun z hz hmem => Finset.disjoint_left.mp h2 (Finset.mem_image_of_mem _ hz)
          (Finset.mem_inter.mpr ⟨hmem, Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hz).1⟩)⟩
  have heq_set : {G : SimpleGraph (Fin n) |
        ((privWitnesses r F e (edgeFinset n G)).card : ℝ) ≤ (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))} =
      {G : SimpleGraph (Fin n) |
        ((W'.filter (fun w => P w (edgeFinset n G ∩ Uw w))).card : ℝ) ≤
          (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))} := by
    ext G; simp [hfilt G]
  rw [heq_set]
  have hchern := binomialRandom_real_chernoff_lower n p W' Uw hUw_sub hUw_disj P 1
    ((1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) zero_le_one
  refine hchern.trans ?_
  -- Lower bound each indicator probability `P(P w) ≥ (3/4) * n^{-(q-1)/q}`
  have hprob_w : ∀ w ∈ W',
      (3 : ℝ) / 4 * (n : ℝ) ^ (-((q - 1 : ℕ) : ℝ) / (q : ℝ)) ≤
        (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ Uw w)} := by
    intro w hw
    have hReq_sub : Req ⊆ VF := reqVerts_subset_suppVerts r F he
    have hset_w : {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ Uw w)} =
        {G : SimpleGraph (Fin n) | (allEdges n |>.filter (· ∈ G.edgeSet)) ∩ Uw w = ReqE w} := by
      ext G
      change P w (edgeFinset n G ∩ Uw w) ↔ edgeFinset n G ∩ Uw w = ReqE w
      have hReqE_sub_Uw : ReqE w ⊆ Uw w := Finset.image_subset_image hReq_sub
      have hunion : Uw w = ReqE w ∪ NonE w := by
        ext a
        simp only [Uw, ReqE, NonE, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
        constructor
        · rintro ⟨z, hz, rfl⟩
          by_cases hzr : z ∈ Req
          · exact Or.inl ⟨z, hzr, rfl⟩
          · exact Or.inr ⟨z, ⟨hz, hzr⟩, rfl⟩
        · rintro (⟨z, hz, rfl⟩ | ⟨z, ⟨hz, _⟩, rfl⟩)
          · exact ⟨z, hReq_sub hz, rfl⟩
          · exact ⟨z, hz, rfl⟩
      constructor
      · rintro ⟨h1, h2⟩
        refine Finset.Subset.antisymm ?_ h1
        intro a ha
        have haUw : a ∈ Uw w := (Finset.mem_inter.mp ha).2
        rw [hunion, Finset.mem_union] at haUw
        rcases haUw with hr | hn'
        · exact hr
        · exact absurd ha (Finset.disjoint_left.mp h2 hn')
      · intro heq
        rw [heq]
        refine ⟨Finset.Subset.refl _, ?_⟩
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp ha1
        obtain ⟨z2, hz2, heq2⟩ := Finset.mem_image.mp ha2
        rw [Sym2.eq_iff] at heq2
        rcases heq2 with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact (Finset.mem_sdiff.mp hz1).2 hz2
        · exact hw_not_VF w hw (h1 ▸ (Finset.mem_sdiff.mp hz1).1)
    rw [hset_w, binomialRandom_real_edge_cylinder n p (Uw w) (ReqE w) (hUw_sub w hw)
      (Finset.image_subset_image hReq_sub)]
    have hcard_ReqE : (ReqE w).card = q - 1 := by
      dsimp only [ReqE]
      rw [Finset.card_image_of_injOn]
      · rw [card_reqVerts r hr e (hFdiag e he) (hFr e he)]; omega
      · intro z1 hz1 z2 hz2 heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact absurd (h1 ▸ hReq_sub hz2) (hw_not_VF w hw)
    have hcard_sub : (Uw w).card - (ReqE w).card ≤ VF.card :=
      (Nat.sub_le _ _).trans Finset.card_image_le
    rw [hcard_ReqE, sparseProbability_pow_pred hα]
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    have h1sub : (3 : ℝ) / 4 ≤ (1 - (p : ℝ)) ^ ((Uw w).card - (q - 1)) := by
      calc (3 : ℝ) / 4 ≤ 1 - (VF.card : ℝ) * (p : ℝ) := by
            have hp_eq : (p : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) := rfl
            rw [hp_eq]
            linarith
        _ ≤ 1 - (((Uw w).card - (q - 1) : ℕ) : ℝ) * (p : ℝ) := by
            have hle : (((Uw w).card - (q - 1) : ℕ) : ℝ) ≤ (VF.card : ℝ) := by
              rw [← hcard_ReqE]; exact Nat.cast_le.mpr hcard_sub
            nlinarith
        _ ≤ (1 - (p : ℝ)) ^ ((Uw w).card - (q - 1)) := one_sub_pow_ge_one_sub_mul hp0 hp1 _
    rw [mul_comm ((3 : ℝ) / 4)]
    exact mul_le_mul_of_nonneg_left h1sub (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hμ_ge : (9 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤
      ∑ w ∈ W', (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ Uw w)} := by
    calc (9 : ℝ) / 16 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))
      _ = ((3 : ℝ) / 4 * (n : ℝ)) * ((3 : ℝ) / 4 * (n : ℝ) ^ (-((q - 1 : ℕ) : ℝ) / (q : ℝ))) := by
          rw [show ((3 : ℝ) / 4 * (n : ℝ)) * ((3 : ℝ) / 4 * (n : ℝ) ^ (-((q - 1 : ℕ) : ℝ) / (q : ℝ))) =
            (9 : ℝ) / 16 * ((n : ℝ) * (n : ℝ) ^ (-((q - 1 : ℕ) : ℝ) / (q : ℝ))) by ring,
            n_mul_rpow_pred hq hn]
      _ ≤ (W'.card : ℝ) * ((3 : ℝ) / 4 * (n : ℝ) ^ (-((q - 1 : ℕ) : ℝ) / (q : ℝ))) :=
          mul_le_mul_of_nonneg_right hW_big (by positivity)
      _ = ∑ _w ∈ W', ((3 : ℝ) / 4 * (n : ℝ) ^ (-((q - 1 : ℕ) : ℝ) / (q : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ W', (SimpleGraph.binomialRandom (Fin n) p).real
            {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ Uw w)} :=
          Finset.sum_le_sum hprob_w
  refine Real.exp_le_exp.mpr ?_
  have hexp_neg1 : Real.exp (-1) ≤ (2 : ℝ) / 5 := by
    rw [Real.exp_neg]
    have h1 : (5 : ℝ) / 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (Real.exp 1)⁻¹ ≤ ((5 : ℝ) / 2)⁻¹ :=
      (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).mpr h1
    norm_num at h2
    exact h2
  have hneg : Real.exp (-1) - 1 ≤ -(3 : ℝ) / 5 := by linarith
  have hrpow_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by positivity
  nlinarith

/-! ## Part 5: Conditional Matching Bound and Global `UnivPairs` Bound for `q ≥ 3` -/

/-- Bipartite cut edge set between `V' = Vset n \ VF` and `W' = Wset n \ VF`. -/
noncomputable def cutEdges {kr n : ℕ} (r : Fin kr → Fin n) (F : Finset (Sym2 (Fin n))) :
    Finset (Sym2 (Fin n)) :=
  ((Vset n \ suppVerts r F) ×ˢ (Wset n \ suppVerts r F)).image (fun p => s(p.1, p.2))

lemma cutEdges_subset_allEdges {kr n : ℕ} (r : Fin kr → Fin n) (F : Finset (Sym2 (Fin n))) :
    cutEdges r F ⊆ allEdges n := by
  intro a ha
  obtain ⟨⟨v, w⟩, hvw, rfl⟩ := Finset.mem_image.mp ha
  rw [mem_allEdges, Sym2.mk_isDiag_iff]
  have hv : v ∈ Vset n := (Finset.mem_sdiff.mp (Finset.mem_product.mp hvw).1).1
  have hw : w ∉ Vset n := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_product.mp hvw).2).1).2
  intro h; dsimp only at h; exact hw (h ▸ hv)

/-- Vertices `v ∈ V' = Vset n \ VF` with no edge in `T` to any witness `w ∈ Vset n ∪ VF`
of any pair `e ∈ F`. -/
noncomputable def cleanVerts {kr n : ℕ} (r : Fin kr → Fin n) (F : Finset (Sym2 (Fin n)))
    (T : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  (Vset n \ suppVerts r F).filter (fun v =>
    ∀ e ∈ F, ∀ w ∈ Vset n ∪ suppVerts r F,
      (∀ z ∈ reqVerts r e, s(w, z) ∈ T) → s(v, w) ∉ T)

/-- For a fixed valid `(r, F, S)`, conditioned on `U_out = allEdges n \ cutEdges r F`,
if `GoodOut T` holds, then the probability that no `v ∈ Vset n \ VF` realizes `(F, S)`
is at most `exp (-(1/2) * n^{1/2} * exp (-7 * M))`. -/
lemma prob_pair_cond_fail_ge3_le {q n M : ℕ} (hn : 2 ≤ n)
    (hα : (0 : ℝ) < (1 : ℝ) / (q : ℝ))
    (r : Fin (q - 3) → Fin n)
    (F S : Finset (Sym2 (Fin n))) (hFM : F.card ≤ M) (hSF : S ⊆ F)
    (hFdiag : ∀ e ∈ F, ¬ e.IsDiag) (hFr : ∀ e ∈ F, ∀ i : Fin (q - 3), r i ∉ e)
    (hp_half : (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) ≤ 1 / 2) :
    let Ucut := cutEdges r F
    let Uout := allEdges n \ Ucut
    let GoodOut (T : Finset (Sym2 (Fin n))) : Prop :=
      (1 : ℝ) / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((cleanVerts r F T).card : ℝ) ∧
      (∀ e ∈ F, (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤ ((privWitnesses r F e T).card : ℝ)) ∧
      (∀ e ∈ F, ((allWitnessesW r F e T).card : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))
    let BadCut (T K : Finset (Sym2 (Fin n))) : Prop :=
      ∀ v ∈ cleanVerts r F T, ¬ (
        (∀ w ∈ (F \ S).biUnion (fun e => allWitnessesW r F e T), s(v, w) ∉ K) ∧
        (∀ e ∈ S, ∃ w ∈ privWitnesses r F e T, s(v, w) ∈ K))
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / (q : ℝ)) hα).real
      {G : SimpleGraph (Fin n) |
        GoodOut (edgeFinset n G ∩ Uout) ∧ BadCut (edgeFinset n G ∩ Uout) (edgeFinset n G ∩ Ucut)} ≤
      Real.exp (-(1 : ℝ) / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-7 * (M : ℝ))) := by
  classical
  dsimp only
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / (q : ℝ)) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  set Ucut := cutEdges r F
  set Uout := allEdges n \ Ucut
  set W' := Wset n \ suppVerts r F
  set V' := Vset n \ suppVerts r F
  have hUcut_sub : Ucut ⊆ allEdges n := cutEdges_subset_allEdges r F
  have hUout_sub : Uout ⊆ allEdges n := Finset.sdiff_subset
  have hdisj_OC : Disjoint Uout Ucut := disjoint_sdiff_self_left
  let GoodOut (T : Finset (Sym2 (Fin n))) : Prop :=
    (1 : ℝ) / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((cleanVerts r F T).card : ℝ) ∧
    (∀ e ∈ F, (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤ ((privWitnesses r F e T).card : ℝ)) ∧
    (∀ e ∈ F, ((allWitnessesW r F e T).card : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))
  let BadCut (T K : Finset (Sym2 (Fin n))) : Prop :=
    ∀ v ∈ cleanVerts r F T, ¬ (
      (∀ w ∈ (F \ S).biUnion (fun e => allWitnessesW r F e T), s(v, w) ∉ K) ∧
      (∀ e ∈ S, ∃ w ∈ privWitnesses r F e T, s(v, w) ∈ K))
  refine binomialRandom_real_cond_le n p Uout Ucut hUout_sub hUcut_sub hdisj_OC GoodOut BadCut _
    (Real.exp_nonneg _) ?_
  intro T _ ⟨hVc_big, hPriv_big, hAll_small⟩
  set Vc := cleanVerts r F T
  set Ubad := (F \ S).biUnion (fun e => allWitnessesW r F e T)
  have hVc_sub : Vc ⊆ V' := Finset.filter_subset _ _
  have hUbad_sub : Ubad ⊆ W' := Finset.biUnion_subset.mpr fun e _ => Finset.filter_subset _ _
  have hPriv_sub : ∀ e, privWitnesses r F e T ⊆ W' := fun e => Finset.filter_subset _ _
  -- Disjoint edge supports `Uv v = {s(v, w) | w ∈ W'}` across `v ∈ Vc`
  let Uv (v : Fin n) : Finset (Sym2 (Fin n)) := W'.image (fun w => s(v, w))
  have hUv_sub_cut : ∀ v ∈ Vc, Uv v ⊆ Ucut := by
    intro v hv a ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨(v, w), Finset.mem_product.mpr ⟨hVc_sub hv, hw⟩, rfl⟩
  have hUv_sub : ∀ v ∈ Vc, Uv v ⊆ allEdges n := fun v hv => (hUv_sub_cut v hv).trans hUcut_sub
  have hUv_disj : (Vc : Set (Fin n)).PairwiseDisjoint Uv := by
    intro v1 hv1 v2 hv2 hne
    change Disjoint (Uv v1) (Uv v2)
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp ha1
    obtain ⟨w2, hw2, heq⟩ := Finset.mem_image.mp ha2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne h1.symm
    · have hv2V : v2 ∈ Vset n := (Finset.mem_sdiff.mp (hVc_sub hv2)).1
      have hw1nV : w1 ∉ Vset n := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw1).1).2
      exact hw1nV (h1 ▸ hv2V)
  let MatchV (v : Fin n) (K : Finset (Sym2 (Fin n))) : Prop :=
    (∀ w ∈ Ubad, s(v, w) ∉ K) ∧ (∀ e ∈ S, ∃ w ∈ privWitnesses r F e T, s(v, w) ∈ K)
  have hset_eq : {G : SimpleGraph (Fin n) |
      ∀ v ∈ Vc, ¬ ((∀ w ∈ Ubad, s(v, w) ∉ edgeFinset n G ∩ Ucut) ∧
        (∀ e ∈ S, ∃ w ∈ privWitnesses r F e T, s(v, w) ∈ edgeFinset n G ∩ Ucut))} =
      {G : SimpleGraph (Fin n) | ∀ v ∈ Vc, ¬ MatchV v (edgeFinset n G ∩ Uv v)} := by
    ext G
    simp only [Set.mem_ofPred_eq, MatchV]
    refine forall₂_congr fun v hv => not_congr (and_congr ?_ ?_)
    · refine forall₂_congr fun w hw => not_congr ?_
      have hm1 : s(v, w) ∈ Uv v := Finset.mem_image_of_mem _ (hUbad_sub hw)
      have hm2 : s(v, w) ∈ Ucut := hUv_sub_cut v hv hm1
      simp [Finset.mem_inter, hm1, hm2]
    · refine forall₂_congr fun e _ => exists_congr fun w => and_congr_right fun hw => ?_
      have hm1 : s(v, w) ∈ Uv v := Finset.mem_image_of_mem _ (hPriv_sub e hw)
      have hm2 : s(v, w) ∈ Ucut := hUv_sub_cut v hv hm1
      simp [Finset.mem_inter, hm1, hm2]
  rw [hset_eq, binomialRandom_real_indep_finset n p Vc Uv hUv_sub hUv_disj (fun v K => ¬ MatchV v K)]
  -- For each `v ∈ Vc`, lower bound `P(MatchV v) ≥ exp (-7 * M)`
  have hmatch_ge : ∀ v ∈ Vc,
      Real.exp (-7 * (M : ℝ)) ≤
        (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | MatchV v (edgeFinset n G ∩ Uv v)} := by
    intro v hv
    let Ebad : Finset (Sym2 (Fin n)) := Ubad.image (fun w => s(v, w))
    let Epriv (e : Sym2 (Fin n)) : Finset (Sym2 (Fin n)) :=
      (privWitnesses r F e T).image (fun w => s(v, w))
    let Esup : Finset (Sym2 (Fin n)) := S.biUnion Epriv
    have hEbad_sub : Ebad ⊆ allEdges n := fun a ha => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
      exact hUv_sub v hv (Finset.mem_image_of_mem _ (hUbad_sub hw))
    have hEpriv_sub : ∀ e, Epriv e ⊆ allEdges n := fun e a ha => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
      exact hUv_sub v hv (Finset.mem_image_of_mem _ (hPriv_sub e hw))
    have hEsup_sub : Esup ⊆ allEdges n := Finset.biUnion_subset.mpr fun e _ => hEpriv_sub e
    have hdisj_v : ∀ {A B : Finset (Fin n)}, A ⊆ W' → B ⊆ W' → Disjoint A B →
        Disjoint (A.image (fun w => s(v, w))) (B.image (fun w => s(v, w))) := by
      intro A B hA hB hAB
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp ha1
      obtain ⟨w2, hw2, heq⟩ := Finset.mem_image.mp ha2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact Finset.disjoint_left.mp hAB hw1 hw2
      · have hvV : v ∈ Vset n := (Finset.mem_sdiff.mp (hVc_sub hv)).1
        have hw1nV : w1 ∉ Vset n := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hA hw1)).1).2
        exact hw1nV (h1 ▸ hvV)
    have hdisj_bad_sup : Disjoint Ebad Esup := by
      rw [Finset.disjoint_biUnion_right]
      intro e he
      refine hdisj_v hUbad_sub (hPriv_sub e) ?_
      rw [Finset.disjoint_biUnion_left]
      intro e' he'
      have he'F : e' ∈ F := (Finset.mem_sdiff.mp he').1
      have hne : e ≠ e' := fun h => (Finset.mem_sdiff.mp he').2 (h ▸ he)
      exact (privWitnesses_disjoint_allWitnessesW r F hFdiag hFr (hSF he) he'F hne T).symm
    have hdisj_priv : (S : Set (Sym2 (Fin n))).PairwiseDisjoint Epriv := by
      intro e1 he1 e2 he2 hne
      change Disjoint (Epriv e1) (Epriv e2)
      refine hdisj_v (hPriv_sub e1) (hPriv_sub e2) ?_
      exact (privWitnesses_disjoint_allWitnessesW r F hFdiag hFr (hSF he1) (hSF he2) hne T).mono_right
        (privWitnesses_subset_allWitnessesW r F e2 T)
    have hmatch_eq : {G : SimpleGraph (Fin n) | MatchV v (edgeFinset n G ∩ Uv v)} =
        {G : SimpleGraph (Fin n) |
          Disjoint Ebad (edgeFinset n G ∩ Ebad) ∧
          (∀ e ∈ S, ¬ Disjoint (Epriv e) ((edgeFinset n G ∩ Esup) ∩ Epriv e))} := by
      ext G
      simp only [Set.mem_ofPred_eq, MatchV]
      refine and_congr ?_ ?_
      · constructor
        · intro h
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha1
          exact h w hw (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha2).1,
            Finset.mem_image_of_mem _ (hUbad_sub hw)⟩)
        · intro h w hw hmem
          exact Finset.disjoint_left.mp h (Finset.mem_image_of_mem _ hw)
            (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hmem).1, Finset.mem_image_of_mem _ hw⟩)
      · refine forall₂_congr fun e he => ?_
        have hEp_sub_Es : Epriv e ⊆ Esup := Finset.subset_biUnion_of_mem _ he
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hEp_sub_Es, Finset.not_disjoint_iff]
        constructor
        · rintro ⟨w, hw, hmem⟩
          exact ⟨s(v, w), Finset.mem_image_of_mem _ hw,
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hmem).1, Finset.mem_image_of_mem _ hw⟩⟩
        · rintro ⟨a, ha1, ha2⟩
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha1
          exact ⟨w, hw, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha2).1,
            Finset.mem_image_of_mem _ (hPriv_sub e hw)⟩⟩
    rw [hmatch_eq, binomialRandom_real_indep_two n p Ebad Esup hEbad_sub hEsup_sub hdisj_bad_sup
      (fun K => Disjoint Ebad K) (fun K => ∀ e ∈ S, ¬ Disjoint (Epriv e) (K ∩ Epriv e))]
    have hEsup_eq : {G : SimpleGraph (Fin n) |
        ∀ e ∈ S, ¬ Disjoint (Epriv e) ((edgeFinset n G ∩ Esup) ∩ Epriv e)} =
        {G : SimpleGraph (Fin n) |
          ∀ e ∈ S, ¬ Disjoint (Epriv e) (edgeFinset n G ∩ Epriv e)} := by
      ext G; simp only [Set.mem_ofPred_eq]
      refine forall₂_congr fun e he => ?_
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem _ he)]
    rw [hEsup_eq, binomialRandom_real_indep_finset n p S Epriv (fun e _ => hEpriv_sub e) hdisj_priv
      (fun e K => ¬ Disjoint (Epriv e) K)]
    -- Factor 1: `P(no edge in Ebad) = (1 - p)^|Ebad| ≥ exp (-4 * M)`
    have hfac1 : Real.exp (-4 * (M : ℝ)) ≤
        (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | Disjoint Ebad (edgeFinset n G ∩ Ebad)} := by
      have hno_eq : {G : SimpleGraph (Fin n) | Disjoint Ebad (edgeFinset n G ∩ Ebad)} =
          {G : SimpleGraph (Fin n) | Disjoint (edgeFinset n G) Ebad} := by
        ext G; simp only [Set.mem_ofPred_eq, Finset.disjoint_left, Finset.mem_inter]
        exact ⟨fun h a ha1 ha2 => h ha2 ⟨ha1, ha2⟩, fun h a ha1 ha2 => h ha2.1 ha1⟩
      rw [hno_eq, binomialRandom_real_no_edges n p Ebad hEbad_sub]
      have hcard_Ebad : (Ebad.card : ℝ) ≤ 2 * (M : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
        have h1 : Ebad.card ≤ Ubad.card := Finset.card_image_le
        have h2 : (Ubad.card : ℝ) ≤ ∑ e ∈ F \ S, ((allWitnessesW r F e T).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have h3 : ∑ e ∈ F \ S, ((allWitnessesW r F e T).card : ℝ) ≤
            ∑ _e ∈ F \ S, (2 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :=
          Finset.sum_le_sum fun e he => hAll_small e (Finset.mem_sdiff.mp he).1
        rw [Finset.sum_const, nsmul_eq_mul] at h3
        have h4 : ((F \ S).card : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hFM
        have hcast : (Ebad.card : ℝ) ≤ (Ubad.card : ℝ) := Nat.cast_le.mpr h1
        have hrpow_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by positivity
        nlinarith
      have h1 : Real.exp (-2 * (p : ℝ)) ≤ 1 - (p : ℝ) :=
        one_sub_ge_exp_neg_two_mul p.2.1 hp_half
      calc Real.exp (-4 * (M : ℝ))
        _ ≤ Real.exp (-2 * (Ebad.card : ℝ) * (p : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hpn : (p : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) = 1 := by
              change (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) = 1
              rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
              simp
            have hmul := mul_le_mul_of_nonneg_right hcard_Ebad p.2.1
            have : 2 * (M : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * (p : ℝ) = 2 * (M : ℝ) := by
              calc 2 * (M : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * (p : ℝ)
                _ = 2 * (M : ℝ) * ((p : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by ring
                _ = 2 * (M : ℝ) := by rw [hpn, mul_one]
            linarith
        _ = (Real.exp (-2 * (p : ℝ))) ^ Ebad.card := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - (p : ℝ)) ^ Ebad.card := pow_le_pow_left₀ (Real.exp_nonneg _) h1 Ebad.card
    -- Factor 2: For each `e ∈ S`, `P(hit Epriv e) ≥ exp (-3)`
    have hfac2_e : ∀ e ∈ S,
        Real.exp (-3) ≤ (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | ¬ Disjoint (Epriv e) (edgeFinset n G ∩ Epriv e)} := by
      intro e he
      have hcomp_eq : {G : SimpleGraph (Fin n) | ¬ Disjoint (Epriv e) (edgeFinset n G ∩ Epriv e)} =
          {G : SimpleGraph (Fin n) | Disjoint (edgeFinset n G) (Epriv e)}ᶜ := by
        ext G; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
        refine not_congr ?_
        simp only [Finset.disjoint_left, Finset.mem_inter]
        exact ⟨fun h a ha1 ha2 => h ha2 ⟨ha1, ha2⟩, fun h a ha1 ha2 => h ha2.1 ha1⟩
      rw [hcomp_eq, measureReal_compl_eq, binomialRandom_real_no_edges n p (Epriv e) (hEpriv_sub e)]
      have hcard_Ep : (Epriv e).card = (privWitnesses r F e T).card := by
        dsimp only [Epriv]
        rw [Finset.card_image_of_injOn]
        intro w1 hw1 w2 hw2 heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · have hvV : v ∈ Vset n := (Finset.mem_sdiff.mp (hVc_sub hv)).1
          have hw2nV : w2 ∉ Vset n := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPriv_sub e hw2)).1).2
          exact absurd (h1 ▸ hvV) hw2nV
      have hpow_le : (1 - (p : ℝ)) ^ (Epriv e).card ≤ Real.exp (-(1 : ℝ) / 4) := by
        have h1 : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
          have := Real.add_one_le_exp (-(p : ℝ)); linarith
        have h2 : (1 - (p : ℝ)) ^ (Epriv e).card ≤ Real.exp (-((Epriv e).card : ℝ) * (p : ℝ)) := by
          calc (1 - (p : ℝ)) ^ (Epriv e).card
            _ ≤ (Real.exp (-(p : ℝ))) ^ (Epriv e).card :=
                pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) h1 _
            _ = Real.exp (-((Epriv e).card : ℝ) * (p : ℝ)) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
        refine h2.trans (Real.exp_le_exp.mpr ?_)
        have hge := hPriv_big e (hSF he)
        rw [← hcard_Ep] at hge
        have hpn : (p : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) = 1 := by
          change (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) = 1
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]; simp
        have hmul := mul_le_mul_of_nonneg_right hge p.2.1
        have : (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * (p : ℝ) = 1 / 4 := by
          calc (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * (p : ℝ)
            _ = (1 : ℝ) / 4 * ((p : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by ring
            _ = 1 / 4 := by rw [hpn, mul_one]
        linarith
      have hhalf := one_sub_exp_neg_ge_half (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4) (by norm_num)
      have hexp3 : Real.exp (-3) ≤ (1 : ℝ) / 8 := by
        rw [show (-3 : ℝ) = -(3 : ℝ) by ring, Real.exp_neg]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he3 : (8 : ℝ) ≤ Real.exp 3 := by
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
            _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        have := (inv_le_inv₀ (Real.exp_pos 3) (by norm_num : (0 : ℝ) < 8)).mpr he3
        norm_num at this ⊢
        exact this
      rw [show -((1 : ℝ) / 4) = -(1 : ℝ) / 4 by ring] at hhalf
      linarith
    have hfac2 : Real.exp (-3 * (M : ℝ)) ≤
        ∏ e ∈ S, (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) | ¬ Disjoint (Epriv e) (edgeFinset n G ∩ Epriv e)} := by
      calc Real.exp (-3 * (M : ℝ))
        _ ≤ Real.exp (-3 * (S.card : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hSM : (S.card : ℝ) ≤ (M : ℝ) :=
              Nat.cast_le.mpr ((Finset.card_le_card hSF).trans hFM)
            linarith
        _ = (Real.exp (-3)) ^ S.card := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ = ∏ _e ∈ S, Real.exp (-3) := by rw [Finset.prod_const]
        _ ≤ ∏ e ∈ S, _ := prod_le_prod_of_nonneg S _ _ (fun _ _ => Real.exp_nonneg _) hfac2_e
    calc Real.exp (-7 * (M : ℝ))
      _ = Real.exp (-4 * (M : ℝ)) * Real.exp (-3 * (M : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul hfac1 hfac2 (Real.exp_nonneg _) measureReal_nonneg
  -- Combine across `v ∈ Vc`
  have hcompl_v : ∀ v ∈ Vc,
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | ¬ MatchV v (edgeFinset n G ∩ Uv v)} ≤
        Real.exp (-Real.exp (-7 * (M : ℝ))) := by
    intro v hv
    have hcomp_eq : {G : SimpleGraph (Fin n) | ¬ MatchV v (edgeFinset n G ∩ Uv v)} =
        {G : SimpleGraph (Fin n) | MatchV v (edgeFinset n G ∩ Uv v)}ᶜ := rfl
    rw [hcomp_eq, measureReal_compl_eq]
    have h1 := hmatch_ge v hv
    have h2 := Real.add_one_le_exp (-Real.exp (-7 * (M : ℝ)))
    linarith
  calc ∏ v ∈ Vc, (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) | ¬ MatchV v (edgeFinset n G ∩ Uv v)}
    _ ≤ ∏ _v ∈ Vc, Real.exp (-Real.exp (-7 * (M : ℝ))) :=
        prod_le_prod_of_nonneg Vc _ _ (fun _ _ => measureReal_nonneg) hcompl_v
    _ = Real.exp (-(Vc.card : ℝ) * Real.exp (-7 * (M : ℝ))) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(1 : ℝ) / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-7 * (M : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_right hVc_big (Real.exp_nonneg (-7 * (M : ℝ)))
        linarith

/-- Union-bound `UnivPairs` failure probability for `relPredH1Ge3 q` (`q ≥ 3`) under `G(n, n^{-1/q})`. -/
lemma prob_univ_fail_ge3_le {q n M : ℕ} (hq : 3 ≤ q) (hn : 2 ≤ n)
    (hα : (0 : ℝ) < (1 : ℝ) / (q : ℝ))
    (hp_half : (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) ≤ 1 / 2)
    (hVF_small : ((q - 3 + 2 * M : ℕ) : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) ≤ 1 / 4)
    (hW_big : (3 : ℝ) / 4 * (n : ℝ) ≤ (n : ℝ) - (n : ℝ) ^ ((1 : ℝ) / 2) - ((q - 3 + 2 * M : ℕ) : ℝ))
    (hVclean_big : (1 : ℝ) / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
      (n : ℝ) ^ ((1 : ℝ) / 2) - 1 - ((q - 3 + 2 * M : ℕ) : ℝ) -
      (M : ℝ) * (2 * (q : ℝ) * Real.log (n : ℝ) + ((q - 3 + 2 * M : ℕ) : ℝ)) *
        (4 * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / (q : ℝ)) + 4 * Real.log (n : ℝ))) :
    (ShelahSpencerZeroOneLaw.sparseRandomGraph n ((1 : ℝ) / (q : ℝ)) hα).real
      {G : SimpleGraph (Fin n) | ¬ UnivPairs (evalRel (relPredH1Ge3 q) G) M} ≤
      (n : ℝ)⁻¹ +
      Real.exp 2 * (n : ℝ) ^ (-((q + 1 : ℕ) : ℝ)) +
      (n : ℝ) ^ (q - 1) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) +
      (n : ℝ) ^ (q - 3) * ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M *
        ((M : ℝ) * Real.exp (-(1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) +
         Real.exp (-(1 : ℝ) / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-7 * (M : ℝ)))) := by
  classical
  set p := ShelahSpencerZeroOneLaw.sparseProbability n ((1 : ℝ) / (q : ℝ)) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _
  -- Index all `F` of size `≤ M` via `g : Fin M → Option (Fin n × Fin n)`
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
        let e : Sym2 (Fin n) := (eF.symm ⟨i.val, h⟩).val
        some (Quot.out e)
      else none
    refine ⟨g, ?_⟩
    ext a
    simp only [Fof, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [g] at hi
      split_ifs at hi with hlt
      · simp only [Finset.mem_singleton] at hi
        subst hi
        have hout : s((Quot.out (eF.symm ⟨i.val, hlt⟩).val).1,
            (Quot.out (eF.symm ⟨i.val, hlt⟩).val).2) = (eF.symm ⟨i.val, hlt⟩).val :=
          Quot.out_eq _
        rw [hout]
        exact (eF.symm ⟨i.val, hlt⟩).2
      · simp at hi
    · intro ha
      let idx := eF ⟨a, ha⟩
      refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hFM⟩, ?_⟩
      dsimp only [g]
      simp only [idx.isLt, ↓reduceDIte, Finset.mem_singleton]
      have hout : s((Quot.out (eF.symm ⟨idx.val, idx.isLt⟩).val).1,
          (Quot.out (eF.symm ⟨idx.val, idx.isLt⟩).val).2) = (eF.symm ⟨idx.val, idx.isLt⟩).val :=
        Quot.out_eq _
      rw [hout]
      have hsym : eF.symm ⟨idx.val, idx.isLt⟩ = ⟨a, ha⟩ := by
        simp [idx]
      exact (congrArg Subtype.val hsym).symm
  -- Index `S ⊆ Fof g` via `mask : Fin M → Bool`
  let Sof (g : Fin M → Option (Fin n × Fin n)) (mask : Fin M → Bool) : Finset (Sym2 (Fin n)) :=
    Finset.univ.biUnion fun i => match g i with
      | none => ∅
      | some xy => if mask i then {s(xy.1, xy.2)} else ∅
  have hSof_sub : ∀ g mask, Sof g mask ⊆ Fof g := by
    intro g mask a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    cases hgi : g i with
    | none => simp [hgi] at hi
    | some xy =>
      simp only [hgi] at hi ⊢
      split_ifs at hi
      · exact hi
      · simp at hi
  -- Global good event
  let Glob (G : SimpleGraph (Fin n)) : Prop :=
    GoodDegV q n G ∧ GoodCommonV q n G ∧ GoodCommonAll q n G
  -- Per-index bad event
  let Idx := (Fin (q - 3) → Fin n) × (Fin M → Option (Fin n × Fin n)) × (Fin M → Bool)
  let BadIdx (idx : Idx) (G : SimpleGraph (Fin n)) : Prop :=
    let r := idx.1
    let F := Fof idx.2.1
    let S := Sof idx.2.1 idx.2.2
    Function.Injective r ∧ (∀ e ∈ F, ¬ e.IsDiag) ∧ (∀ e ∈ F, ∀ i, r i ∉ e) ∧
    ((∃ e ∈ F, ((privWitnesses r F e (edgeFinset n G)).card : ℝ) ≤
        (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ∨
      let Ucut := cutEdges r F
      let Uout := allEdges n \ Ucut
      ((1 : ℝ) / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((cleanVerts r F (edgeFinset n G ∩ Uout)).card : ℝ) ∧
        (∀ e ∈ F, (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤
          ((privWitnesses r F e (edgeFinset n G ∩ Uout)).card : ℝ)) ∧
        (∀ e ∈ F, ((allWitnessesW r F e (edgeFinset n G ∩ Uout)).card : ℝ) ≤
          2 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) ∧
      (∀ v ∈ cleanVerts r F (edgeFinset n G ∩ Uout), ¬ (
        (∀ w ∈ (F \ S).biUnion (fun e => allWitnessesW r F e (edgeFinset n G ∩ Uout)),
          s(v, w) ∉ edgeFinset n G ∩ Ucut) ∧
        (∀ e ∈ S, ∃ w ∈ privWitnesses r F e (edgeFinset n G ∩ Uout),
          s(v, w) ∈ edgeFinset n G ∩ Ucut))))
  -- Step 1: Deterministic inclusion `¬ UnivPairs G M ⊆ ¬ Glob G ∪ ⋃ idx, BadIdx idx G`
  have hcover : {G : SimpleGraph (Fin n) | ¬ UnivPairs (evalRel (relPredH1Ge3 q) G) M} ⊆
      ({G | ¬ GoodDegV q n G} ∪ {G | ¬ GoodCommonV q n G} ∪ {G | ¬ GoodCommonAll q n G}) ∪
      ⋃ idx ∈ (Finset.univ : Finset Idx), {G | BadIdx idx G} := by
    intro G hnotU
    by_cases hG1 : GoodDegV q n G
    · by_cases hG2 : GoodCommonV q n G
      · by_cases hG3 : GoodCommonAll q n G
        · refine Set.mem_union_right _ ?_
          simp only [Set.mem_ofPred_eq, UnivPairs, not_forall, not_exists] at hnotU
          obtain ⟨r, hr, F, hFM, hFdiag, hFr, f, hnoV⟩ := hnotU
          obtain ⟨g, rfl⟩ := hFof_surj F hFM
          let mask : Fin M → Bool := fun i => match g i with
            | none => false
            | some xy => f s(xy.1, xy.2)
          have hSof_eq : Sof g mask = (Fof g).filter (fun e => f e = true) := by
            ext e
            simp only [Sof, Fof, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            constructor
            · rintro ⟨i, hi⟩
              cases hgi : g i with
              | none => simp [hgi] at hi
              | some xy =>
                simp only [hgi, mask] at hi
                split_ifs at hi with hf
                · simp only [Finset.mem_singleton] at hi
                  subst hi
                  exact ⟨⟨i, by simp [hgi]⟩, hf⟩
                · simp at hi
            · rintro ⟨⟨i, hi⟩, hfe⟩
              refine ⟨i, ?_⟩
              cases hgi : g i with
              | none => simp [hgi] at hi
              | some xy =>
                simp only [hgi, Finset.mem_singleton] at hi
                subst hi
                simp [hgi, mask, hfe]
          refine Set.mem_biUnion (Finset.mem_univ (r, g, mask)) ?_
          refine ⟨hr, hFdiag, hFr, ?_⟩
          set F := Fof g
          set S := Sof g mask
          set Ucut := cutEdges r F
          set Uout := allEdges n \ Ucut
          -- Note: `privWitnesses`, `allWitnessesW`, `cleanVerts` are unchanged by `∩ Uout`
          have hnot_cut_W_VF : ∀ w ∈ Wset n \ suppVerts r F, ∀ z ∈ suppVerts r F,
              s(w, z) ∉ Ucut := by
            intro w _ z hz hmem
            obtain ⟨⟨v', w'⟩, hvw', heq⟩ := Finset.mem_image.mp hmem
            have hv'n : v' ∉ suppVerts r F := (Finset.mem_sdiff.mp (Finset.mem_product.mp hvw').1).2
            have hw'n : w' ∉ suppVerts r F := (Finset.mem_sdiff.mp (Finset.mem_product.mp hvw').2).2
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact hw'n hz
            · exact hv'n hz
          have hnot_cut_V_VVF : ∀ v ∈ Vset n \ suppVerts r F, ∀ w ∈ Vset n ∪ suppVerts r F,
              s(v, w) ∉ Ucut := by
            intro v _ w hw hmem
            obtain ⟨⟨v', w'⟩, hvw', heq⟩ := Finset.mem_image.mp hmem
            have hw'W : w' ∉ Vset n := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_product.mp hvw').2).1).2
            have hw'VF : w' ∉ suppVerts r F := (Finset.mem_sdiff.mp (Finset.mem_product.mp hvw').2).2
            have hvV : v ∈ Vset n := (Finset.mem_sdiff.mp ‹_›).1
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · rcases Finset.mem_union.mp hw with h | h
              · exact hw'W h
              · exact hw'VF h
            · exact hw'W hvV
          have hnot_cut_VVF_VF : ∀ w ∈ Vset n ∪ suppVerts r F, ∀ z ∈ suppVerts r F,
              s(w, z) ∉ Ucut := by
            intro w _ z hz hmem
            obtain ⟨⟨v', w'⟩, hvw', heq⟩ := Finset.mem_image.mp hmem
            have hv'n : v' ∉ suppVerts r F := (Finset.mem_sdiff.mp (Finset.mem_product.mp hvw').1).2
            have hw'n : w' ∉ suppVerts r F := (Finset.mem_sdiff.mp (Finset.mem_product.mp hvw').2).2
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact hw'n hz
            · exact hv'n hz
          have hpriv_eq : ∀ e ∈ F, privWitnesses r F e (edgeFinset n G ∩ Uout) =
              privWitnesses r F e (edgeFinset n G) := by
            intro e _
            ext w; simp only [privWitnesses, Finset.mem_filter]
            refine and_congr_right fun hw => and_congr ?_ ?_
            · refine forall₂_congr fun z hz => ?_
              have hzVF : z ∈ suppVerts r F := reqVerts_subset_suppVerts r F ‹_› hz
              have hnc := hnot_cut_W_VF w hw z hzVF
              have hne : w ≠ z := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hzVF)
              simp [Uout, Finset.mem_inter, Finset.mem_sdiff, mem_allEdges, Sym2.mk_isDiag_iff, hne, hnc]
            · refine forall₂_congr fun z hz => not_congr ?_
              have hzVF : z ∈ suppVerts r F := (Finset.mem_sdiff.mp hz).1
              have hnc := hnot_cut_W_VF w hw z hzVF
              have hne : w ≠ z := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hzVF)
              simp [Uout, Finset.mem_inter, Finset.mem_sdiff, mem_allEdges, Sym2.mk_isDiag_iff, hne, hnc]
          have hallW_eq : ∀ e ∈ F, allWitnessesW r F e (edgeFinset n G ∩ Uout) =
              allWitnessesW r F e (edgeFinset n G) := by
            intro e he
            ext w; simp only [allWitnessesW, Finset.mem_filter]
            refine and_congr_right fun hw => forall₂_congr fun z hz => ?_
            have hzVF : z ∈ suppVerts r F := reqVerts_subset_suppVerts r F he hz
            have hnc := hnot_cut_W_VF w hw z hzVF
            have hne : w ≠ z := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hzVF)
            simp [Uout, Finset.mem_inter, Finset.mem_sdiff, mem_allEdges, Sym2.mk_isDiag_iff, hne, hnc]
          by_cases hpriv : ∃ e ∈ F, ((privWitnesses r F e (edgeFinset n G)).card : ℝ) ≤
              (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))
          · exact Or.inl hpriv
          · push Not at hpriv
            refine Or.inr ⟨⟨?_, ?_, ?_⟩, ?_⟩
            · -- `|cleanVerts| ≥ (1/2) * n^{1/2}` from `GoodDegV` and `GoodCommonV`
              let BadW : Finset (Fin n) := F.biUnion fun e =>
                (Vset n ∪ suppVerts r F).filter (fun w => ∀ z ∈ reqVerts r e, s(w, z) ∈ edgeFinset n G)
              have hBadW_card : (BadW.card : ℝ) ≤
                  (M : ℝ) * (2 * (q : ℝ) * Real.log (n : ℝ) + ((q - 3 + 2 * M : ℕ) : ℝ)) := by
                have h1 : (BadW.card : ℝ) ≤ ∑ e ∈ F,
                    (((Vset n ∪ suppVerts r F).filter (fun w => ∀ z ∈ reqVerts r e, s(w, z) ∈ edgeFinset n G)).card : ℝ) := by
                  exact_mod_cast Finset.card_biUnion_le
                have h2 : ∀ e ∈ F,
                    (((Vset n ∪ suppVerts r F).filter (fun w => ∀ z ∈ reqVerts r e, s(w, z) ∈ edgeFinset n G)).card : ℝ) ≤
                      2 * (q : ℝ) * Real.log (n : ℝ) + ((q - 3 + 2 * M : ℕ) : ℝ) := by
                  intro e he
                  have hsub_u : (Vset n ∪ suppVerts r F).filter (fun w => ∀ z ∈ reqVerts r e, s(w, z) ∈ edgeFinset n G) ⊆
                      (Vset n).filter (fun w => ∀ z ∈ reqVerts r e, s(w, z) ∈ edgeFinset n G) ∪ suppVerts r F := by
                    intro w hw
                    rcases Finset.mem_union.mp (Finset.mem_filter.mp hw).1 with hv | hvf
                    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, (Finset.mem_filter.mp hw).2⟩)
                    · exact Finset.mem_union_right _ hvf
                  -- Enumerate `reqVerts r e` as `t : Fin (q - 1) → Fin n`
                  have hreq_card : (reqVerts r e).card = q - 1 := by
                    rw [card_reqVerts r hr e (hFdiag e he) (hFr e he)]; omega
                  let t : Fin (q - 1) → Fin n := fun i =>
                    ((reqVerts r e).equivFin.symm (Fin.cast hreq_card.symm i)).val
                  have ht_inj : Function.Injective t := fun i j hij => by
                    have h1' : (reqVerts r e).equivFin.symm (Fin.cast hreq_card.symm i) =
                        (reqVerts r e).equivFin.symm (Fin.cast hreq_card.symm j) := Subtype.ext hij
                    have h2' := (reqVerts r e).equivFin.symm.injective h1'
                    exact Fin.ext (by simpa using congrArg Fin.val h2')
                  have hfilt_eq : (Vset n).filter (fun w => ∀ z ∈ reqVerts r e, s(w, z) ∈ edgeFinset n G) =
                      (Vset n).filter (fun w => ∀ i : Fin (q - 1), G.Adj (t i) w) := by
                    ext w; simp only [Finset.mem_filter]
                    refine and_congr_right fun _ => ?_
                    constructor
                    · intro h i
                      have hmem := h (t i) ((reqVerts r e).equivFin.symm (Fin.cast hreq_card.symm i)).2
                      exact (mem_edgeFinset.mp hmem).symm
                    · intro h z hz
                      let idx := Fin.cast hreq_card ((reqVerts r e).equivFin ⟨z, hz⟩)
                      have htz : t idx = z := by
                        dsimp only [t, idx]
                        simp
                      exact mem_edgeFinset.mpr (htz ▸ (h idx).symm)
                  have hle1 : (((Vset n).filter (fun w => ∀ z ∈ reqVerts r e, s(w, z) ∈ edgeFinset n G)).card : ℝ) ≤
                      2 * (q : ℝ) * Real.log (n : ℝ) := by
                    rw [hfilt_eq]; exact hG2 t ht_inj
                  have hle2 : ((suppVerts r F).card : ℝ) ≤ ((q - 3 + 2 * M : ℕ) : ℝ) := by
                    exact_mod_cast (card_suppVerts_le r F).trans (by omega)
                  have hcu : (((Vset n ∪ suppVerts r F).filter (fun w => ∀ z ∈ reqVerts r e, s(w, z) ∈ edgeFinset n G)).card : ℝ) ≤
                      (((Vset n).filter (fun w => ∀ z ∈ reqVerts r e, s(w, z) ∈ edgeFinset n G)).card : ℝ) +
                      ((suppVerts r F).card : ℝ) := by
                    exact_mod_cast (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
                  linarith
                have h3 := h1.trans (Finset.sum_le_sum h2)
                rw [Finset.sum_const, nsmul_eq_mul] at h3
                have hFM' : (F.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (hFof_card g)
                have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
                have hrhs_nn : 0 ≤ 2 * (q : ℝ) * Real.log (n : ℝ) + ((q - 3 + 2 * M : ℕ) : ℝ) := by positivity
                nlinarith
              -- Every `v ∈ (Vset n \ suppVerts r F) \ cleanVerts` has a neighbor in `BadW`
              have hdirty_sub : (Vset n \ suppVerts r F) \ cleanVerts r F (edgeFinset n G ∩ Uout) ⊆
                  BadW.biUnion (fun w => (Vset n).filter (fun v => G.Adj w v)) := by
                intro v hv
                have hvV' := (Finset.mem_sdiff.mp hv).1
                have hv_notc := (Finset.mem_sdiff.mp hv).2
                simp only [cleanVerts, Finset.mem_filter, hvV', true_and, not_forall] at hv_notc
                obtain ⟨e, he, w, hw, hreq, hvw⟩ := hv_notc
                push Not at hvw
                refine Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩
                · refine Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨hw, fun z hz => (Finset.mem_inter.mp (hreq z hz)).1⟩⟩
                · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvV').1,
                    (mem_edgeFinset.mp (Finset.mem_inter.mp hvw).1).symm⟩
              have hdirty_card : (((Vset n \ suppVerts r F) \ cleanVerts r F (edgeFinset n G ∩ Uout)).card : ℝ) ≤
                  (BadW.card : ℝ) * (4 * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / (q : ℝ)) + 4 * Real.log (n : ℝ)) := by
                have h1 : (((Vset n \ suppVerts r F) \ cleanVerts r F (edgeFinset n G ∩ Uout)).card : ℝ) ≤
                    ∑ w ∈ BadW, (((Vset n).filter (fun v => G.Adj w v)).card : ℝ) := by
                  exact_mod_cast (Finset.card_le_card hdirty_sub).trans Finset.card_biUnion_le
                have h2 := h1.trans (Finset.sum_le_sum fun w _ => hG1 w)
                rw [Finset.sum_const, nsmul_eq_mul] at h2
                exact h2
              have hV_ge : (n : ℝ) ^ ((1 : ℝ) / 2) - 1 ≤ ((Vset n).card : ℝ) := by
                rw [card_Vset_eq (by omega)]
                dsimp only [mV]
                have := Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / 2))
                linarith
              have hclean_sub : cleanVerts r F (edgeFinset n G ∩ Uout) ⊆ Vset n \ suppVerts r F :=
                Finset.filter_subset _ _
              have hcard_eq : ((Vset n \ suppVerts r F).card : ℝ) =
                  ((cleanVerts r F (edgeFinset n G ∩ Uout)).card : ℝ) +
                  (((Vset n \ suppVerts r F) \ cleanVerts r F (edgeFinset n G ∩ Uout)).card : ℝ) := by
                have := Finset.card_sdiff_add_card_eq_card hclean_sub
                rw [add_comm] at this
                exact_mod_cast this.symm
              have hVsdiff : ((Vset n).card : ℝ) - ((suppVerts r F).card : ℝ) ≤ ((Vset n \ suppVerts r F).card : ℝ) := by
                have h1 := Finset.le_card_sdiff (suppVerts r F) (Vset n)
                have h2 : (Vset n).card ≤ (Vset n \ suppVerts r F).card + (suppVerts r F).card := by omega
                have h3 : ((Vset n).card : ℝ) ≤ ((Vset n \ suppVerts r F).card : ℝ) + ((suppVerts r F).card : ℝ) := by
                  exact_mod_cast h2
                linarith
              have hVF_le : ((suppVerts r F).card : ℝ) ≤ ((q - 3 + 2 * M : ℕ) : ℝ) := by
                exact_mod_cast (card_suppVerts_le r F).trans (by omega)
              have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
              have hdeg_nn : 0 ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / (q : ℝ)) + 4 * Real.log (n : ℝ) := by
                have : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / (q : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
                linarith
              have hmul := mul_le_mul_of_nonneg_right hBadW_card hdeg_nn
              linarith
            · intro e he
              rw [hpriv_eq e he]
              exact le_of_lt (hpriv e he)
            · intro e he
              rw [hallW_eq e he]
              have hreq_card : (reqVerts r e).card = q - 1 := by
                rw [card_reqVerts r hr e (hFdiag e he) (hFr e he)]; omega
              let t : Fin (q - 1) → Fin n := fun i =>
                ((reqVerts r e).equivFin.symm (Fin.cast hreq_card.symm i)).val
              have ht_inj : Function.Injective t := fun i j hij => by
                have h1' : (reqVerts r e).equivFin.symm (Fin.cast hreq_card.symm i) =
                    (reqVerts r e).equivFin.symm (Fin.cast hreq_card.symm j) := Subtype.ext hij
                have h2' := (reqVerts r e).equivFin.symm.injective h1'
                exact Fin.ext (by simpa using congrArg Fin.val h2')
              have hsub_all : allWitnessesW r F e (edgeFinset n G) ⊆
                  Finset.univ.filter (fun w => ∀ i : Fin (q - 1), G.Adj (t i) w) := by
                intro w hw
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
                have hmem := (Finset.mem_filter.mp hw).2 (t i)
                  ((reqVerts r e).equivFin.symm (Fin.cast hreq_card.symm i)).2
                exact (mem_edgeFinset.mp hmem).symm
              exact (Nat.cast_le.mpr (Finset.card_le_card hsub_all)).trans (hG3 t ht_inj)
            · -- `BadCut`: if some `v ∈ cleanVerts` satisfied the cut conditions, it would realize `(F, f)`
              intro v hv ⟨hnoBad, hhitGood⟩
              obtain ⟨x, y, hxyF, hne_iff⟩ := hnoV v
              apply hne_iff
              rw [evalRel_relPredH1Ge3]
              by_cases hfe : f s(x, y) = true
              · have hmemS : s(x, y) ∈ S := by rw [hSof_eq]; exact Finset.mem_filter.mpr ⟨hxyF, hfe⟩
                obtain ⟨w, hw, hvw⟩ := hhitGood s(x, y) hmemS
                rw [hpriv_eq s(x, y) hxyF] at hw
                have hw_req := (Finset.mem_filter.mp hw).2.1
                simp only [hfe, iff_true]
                refine ⟨w, (mem_edgeFinset.mp (Finset.mem_inter.mp hvw).1).symm, ?_, ?_, ?_⟩
                · exact mem_edgeFinset.mp (hw_req x (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left x y⟩)))
                · exact mem_edgeFinset.mp (hw_req y (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right x y⟩)))
                · intro i
                  exact mem_edgeFinset.mp (hw_req (r i) (Finset.mem_union_left _
                    (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
              · simp only [Bool.eq_false_iff.mpr hfe, Bool.false_eq_true, iff_false, not_exists, not_and]
                intro w hwv hwx hwy hwr
                have hw_req : ∀ z ∈ reqVerts r s(x, y), s(w, z) ∈ edgeFinset n G := by
                  intro z hz
                  rcases Finset.mem_union.mp hz with hzr | hze
                  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzr
                    exact mem_edgeFinset.mpr (hwr i)
                  · have hze' := (Finset.mem_filter.mp hze).2
                    rw [Sym2.mem_iff] at hze'
                    rcases hze' with rfl | rfl
                    · exact mem_edgeFinset.mpr hwx
                    · exact mem_edgeFinset.mpr hwy
                by_cases hw_VVF : w ∈ Vset n ∪ suppVerts r F
                · have hvc := (Finset.mem_filter.mp hv).2 s(x, y) hxyF w hw_VVF
                  have hvV' := (Finset.mem_filter.mp hv).1
                  have hreq_out : ∀ z ∈ reqVerts r s(x, y), s(w, z) ∈ edgeFinset n G ∩ Uout := by
                    intro z hz
                    have hmem := hw_req z hz
                    have hzVF := reqVerts_subset_suppVerts r F hxyF hz
                    exact Finset.mem_inter.mpr ⟨hmem, Finset.mem_sdiff.mpr
                      ⟨edgeFinset_subset_allEdges n G hmem, hnot_cut_VVF_VF w hw_VVF z hzVF⟩⟩
                  have hvw_mem : s(v, w) ∈ edgeFinset n G := mem_edgeFinset.mpr hwv.symm
                  exact hvc hreq_out (Finset.mem_inter.mpr ⟨hvw_mem, Finset.mem_sdiff.mpr
                    ⟨edgeFinset_subset_allEdges n G hvw_mem, hnot_cut_V_VVF v hvV' w hw_VVF⟩⟩)
                · have hwW' : w ∈ Wset n \ suppVerts r F := by
                    simp only [Wset, Finset.mem_sdiff, Finset.mem_univ, true_and]
                    simp only [Finset.mem_union, not_or] at hw_VVF
                    exact hw_VVF
                  have hmem_sdiff : s(x, y) ∈ F \ S := by
                    rw [Finset.mem_sdiff, hSof_eq, Finset.mem_filter]
                    exact ⟨hxyF, fun h => hfe h.2⟩
                  have hw_all : w ∈ allWitnessesW r F s(x, y) (edgeFinset n G ∩ Uout) := by
                    rw [hallW_eq s(x, y) hxyF]
                    exact Finset.mem_filter.mpr ⟨hwW', hw_req⟩
                  have hvw_mem : s(v, w) ∈ edgeFinset n G := mem_edgeFinset.mpr hwv.symm
                  have hvw_cut : s(v, w) ∈ Ucut := Finset.mem_image.mpr
                    ⟨(v, w), Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hv).1, hwW'⟩, rfl⟩
                  exact hnoBad w (Finset.mem_biUnion.mpr ⟨s(x, y), hmem_sdiff, hw_all⟩)
                    (Finset.mem_inter.mpr ⟨hvw_mem, hvw_cut⟩)
        · exact Set.mem_union_left _ (Set.mem_union_right _ hG3)
      · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ hG2))
    · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hG1))
  -- Step 2: Bound each `BadIdx idx`
  have hbad_idx : ∀ idx ∈ (Finset.univ : Finset Idx),
      (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | BadIdx idx G} ≤
        (M : ℝ) * Real.exp (-(1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) +
        Real.exp (-(1 : ℝ) / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-7 * (M : ℝ))) := by
    intro ⟨r, g, mask⟩ _
    set F := Fof g
    set S := Sof g mask
    by_cases hvalid : Function.Injective r ∧ (∀ e ∈ F, ¬ e.IsDiag) ∧ (∀ e ∈ F, ∀ i, r i ∉ e)
    · obtain ⟨hr, hFdiag, hFr⟩ := hvalid
      have hsub_or : {G : SimpleGraph (Fin n) | BadIdx (r, g, mask) G} ⊆
          (⋃ e ∈ F, {G | ((privWitnesses r F e (edgeFinset n G)).card : ℝ) ≤
            (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))}) ∪
          {G |
            let Ucut := cutEdges r F
            let Uout := allEdges n \ Ucut
            ((1 : ℝ) / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((cleanVerts r F (edgeFinset n G ∩ Uout)).card : ℝ) ∧
              (∀ e ∈ F, (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤
                ((privWitnesses r F e (edgeFinset n G ∩ Uout)).card : ℝ)) ∧
              (∀ e ∈ F, ((allWitnessesW r F e (edgeFinset n G ∩ Uout)).card : ℝ) ≤
                2 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) ∧
            (∀ v ∈ cleanVerts r F (edgeFinset n G ∩ Uout), ¬ (
              (∀ w ∈ (F \ S).biUnion (fun e => allWitnessesW r F e (edgeFinset n G ∩ Uout)),
                s(v, w) ∉ edgeFinset n G ∩ Ucut) ∧
              (∀ e ∈ S, ∃ w ∈ privWitnesses r F e (edgeFinset n G ∩ Uout),
                s(v, w) ∈ edgeFinset n G ∩ Ucut)))} := by
        intro G hG
        rcases hG.2.2.2 with ⟨e, he, hle⟩ | hcond
        · exact Set.mem_union_left _ (Set.mem_biUnion he hle)
        · exact Set.mem_union_right _ hcond
      have hmono := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _)
        (measure_mono hsub_or)
      rw [← measureReal_def, ← measureReal_def] at hmono
      refine hmono.trans ((measureReal_union_le p _ _).trans (add_le_add ?_ ?_))
      · refine (measureReal_biUnion_finset_le p F _).trans ?_
        have hVF_card : ((suppVerts r F).card : ℝ) ≤ ((q - 3 + 2 * M : ℕ) : ℝ) := by
          have hFc : F.card ≤ M := hFof_card g
          exact_mod_cast (card_suppVerts_le r F).trans (by omega)
        have hVF_s : ((suppVerts r F).card : ℝ) * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) ≤ 1 / 4 :=
          (mul_le_mul_of_nonneg_right hVF_card (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans hVF_small
        have hW_b : (3 : ℝ) / 4 * (n : ℝ) ≤ ((Wset n \ suppVerts r F).card : ℝ) := by
          have h1 : (Wset n).card = n - (Vset n).card := by
            rw [Wset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          have h2 : (Wset n).card - (suppVerts r F).card ≤ (Wset n \ suppVerts r F).card :=
            Finset.le_card_sdiff _ _
          have h3 : (n : ℝ) - ((Vset n).card : ℝ) - ((suppVerts r F).card : ℝ) ≤
              ((Wset n \ suppVerts r F).card : ℝ) := by
            have hle_n : (Vset n).card ≤ n := (Finset.card_le_univ _).trans (by simp)
            have h4 : n ≤ (Wset n \ suppVerts r F).card + (Vset n).card + (suppVerts r F).card := by omega
            have h5 : (n : ℝ) ≤ ((Wset n \ suppVerts r F).card : ℝ) + ((Vset n).card : ℝ) + ((suppVerts r F).card : ℝ) := by
              exact_mod_cast h4
            linarith
          have hVle := card_Vset_le n
          linarith
        calc ∑ e ∈ F, _
          _ ≤ ∑ _e ∈ F, Real.exp (-(1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :=
              Finset.sum_le_sum fun e he => prob_privWitnesses_small_le hq (by omega) hα r hr F hFdiag hFr e he hVF_s hW_b
          _ = (F.card : ℝ) * Real.exp (-(1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (M : ℝ) * Real.exp (-(1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hFof_card g)) (Real.exp_nonneg _)
      · exact prob_pair_cond_fail_ge3_le hn hα r F S (hFof_card g) (hSof_sub g mask) hFdiag hFr hp_half
    · have hempty : {G : SimpleGraph (Fin n) | BadIdx (r, g, mask) G} = ∅ := by
        ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hG; exact hvalid ⟨hG.1, hG.2.1, hG.2.2.1⟩
      rw [hempty, measureReal_empty]
      positivity
  -- Step 3: Final union bound
  have hmono_top := ENNReal.toReal_mono (measure_ne_top (SimpleGraph.binomialRandom (Fin n) p) _)
    (measure_mono hcover)
  rw [← measureReal_def, ← measureReal_def] at hmono_top
  refine hmono_top.trans ?_
  have h1 := measureReal_union_le p
    (({G | ¬ GoodDegV q n G} ∪ {G | ¬ GoodCommonV q n G} ∪ {G | ¬ GoodCommonAll q n G}))
    (⋃ idx ∈ (Finset.univ : Finset Idx), {G | BadIdx idx G})
  have h2 := measureReal_union_le p
    ({G | ¬ GoodDegV q n G} ∪ {G | ¬ GoodCommonV q n G}) {G | ¬ GoodCommonAll q n G}
  have h3 := measureReal_union_le p {G | ¬ GoodDegV q n G} {G | ¬ GoodCommonV q n G}
  have h4 := measureReal_biUnion_finset_le p (Finset.univ : Finset Idx) (fun idx => {G | BadIdx idx G})
  have hsum_idx : ∑ idx ∈ (Finset.univ : Finset Idx),
      (SimpleGraph.binomialRandom (Fin n) p).real {G | BadIdx idx G} ≤
      (n : ℝ) ^ (q - 3) * ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M *
        ((M : ℝ) * Real.exp (-(1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) +
         Real.exp (-(1 : ℝ) / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-7 * (M : ℝ)))) := by
    calc ∑ idx ∈ (Finset.univ : Finset Idx), _
      _ ≤ ∑ _idx ∈ (Finset.univ : Finset Idx), _ := Finset.sum_le_sum hbad_idx
      _ = ((Fintype.card Idx : ℕ) : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ = _ := by
          congr 1
          simp only [Idx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_option, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_add]
          ring
  have hg1 := prob_not_GoodDegV_le hn hα
  have hg2 := prob_not_GoodCommonV_le hq hn hα
  have hg3 := prob_not_GoodCommonAll_le (n := n) hq (by omega) hα
  change (SimpleGraph.binomialRandom (Fin n) p).real _ ≤ _ at hg1 hg2 hg3
  linarith

end ShelahSpencerZeroOneLaw.H1UnivGe3
