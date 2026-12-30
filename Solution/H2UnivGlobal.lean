module

public import Mathlib
public import Solution.ProbBounds
public import Solution.H1
public import Solution.H2UnivSpec

/-!
# Global High-Probability Bounds for `H2` Universality (`2 ≤ p < q`)

Proves the four global high-probability upper bounds on `G(n, n^{-p/q})`:
1. `GoodMaxDeg`: every vertex has degree `≤ 4 * n^{(q-p)/q}`.
2. `GoodIsoV`: the number of edges inside `VsetH2` is `≤ (3 / 8) * mVH2`.
3. `GoodDegV`: every vertex has `≤ n^{1/(2q)}` neighbors in `VsetH2`.
4. `GoodAllLayers`: for all injective `r` and distinct `x, y, z ∉ range r`,
   `|layerBSet r z j| ≤ CB j * n^{betaB j / q}` (`j ≤ tx`) and
   `|trunkSet r x y k| ≤ CT p q k * n^{betaT k / q}` (`k ≤ st`).
-/

@[expose] public section

open Filter MeasureTheory Finset unitInterval
open scoped Classical

namespace ShelahSpencerZeroOneLaw.H2UnivGlobal

open ShelahSpencerZeroOneLaw.H1
open ShelahSpencerZeroOneLaw.H2UnivSpec

/-! ## Part 1: Elementary Edge-Cylinder & Real-Power Helpers -/

lemma starEdges_subset_allEdges {n : ℕ} (w : Fin n) (S : Finset (Fin n)) (hw : w ∉ S) :
    S.image (fun v => s(w, v)) ⊆ allEdges n := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
  rw [allEdges, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [Sym2.mk_isDiag_iff]
  exact fun h => hw (h ▸ hv)

lemma card_starEdges {n : ℕ} (w : Fin n) (S : Finset (Fin n)) :
    (S.image (fun v => s(w, v))).card = S.card := by
  refine Finset.card_image_of_injOn ?_
  intro u _ v _ heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

lemma prob_exists_and_all_le {n : ℕ} (pr : I) (w : Fin n)
    (A R : Finset (Fin n)) (hwA : w ∉ A) (hwR : w ∉ R) (hdisj : Disjoint A R) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) |
        (∃ a ∈ A, s(w, a) ∈ edgeFinset n G) ∧ ∀ b ∈ R, s(w, b) ∈ edgeFinset n G} ≤
      (A.card : ℝ) * (pr : ℝ) ^ (R.card + 1) := by
  have hsub : {G : SimpleGraph (Fin n) |
      (∃ a ∈ A, s(w, a) ∈ edgeFinset n G) ∧ ∀ b ∈ R, s(w, b) ∈ edgeFinset n G} ⊆
      ⋃ a ∈ A, {G : SimpleGraph (Fin n) |
        (insert a R).image (fun v => s(w, v)) ⊆ edgeFinset n G} := by
    intro G ⟨⟨a, ha, hwa⟩, hR⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨a, ha, ?_⟩
    intro e he
    rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
    rcases Finset.mem_insert.mp hv with rfl | hvR
    · exact hwa
    · exact hR v hvR
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le A _).trans (le_of_eq ?_))
  calc ∑ a ∈ A, (SimpleGraph.binomialRandom (Fin n) pr).real
        {G : SimpleGraph (Fin n) | (insert a R).image (fun v => s(w, v)) ⊆ edgeFinset n G}
    _ = ∑ _a ∈ A, (pr : ℝ) ^ (R.card + 1) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hwa : w ∉ insert a R := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => hwA (h ▸ ha), hwR⟩
        rw [binomialRandom_real_all_edges n pr _ (starEdges_subset_allEdges w _ hwa),
          card_starEdges, Finset.card_insert_of_notMem (Finset.disjoint_left.mp hdisj ha)]
    _ = (A.card : ℝ) * (pr : ℝ) ^ (R.card + 1) := by rw [Finset.sum_const, nsmul_eq_mul]

lemma prob_exists_pair_and_all_le {n : ℕ} (pr : I) (w : Fin n)
    (A B R : Finset (Fin n)) (hwA : w ∉ A) (hwB : w ∉ B) (hwR : w ∉ R)
    (hAR : Disjoint A R) (hBR : Disjoint B R) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) |
        (∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ s(w, a) ∈ edgeFinset n G ∧ s(w, b) ∈ edgeFinset n G) ∧
        ∀ c ∈ R, s(w, c) ∈ edgeFinset n G} ≤
      (A.card : ℝ) * (B.card : ℝ) * (pr : ℝ) ^ (R.card + 2) := by
  let P := (A ×ˢ B).filter (fun ab => ab.1 ≠ ab.2)
  have hsub : {G : SimpleGraph (Fin n) |
      (∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ s(w, a) ∈ edgeFinset n G ∧ s(w, b) ∈ edgeFinset n G) ∧
      ∀ c ∈ R, s(w, c) ∈ edgeFinset n G} ⊆
      ⋃ ab ∈ P, {G : SimpleGraph (Fin n) |
        (insert ab.1 (insert ab.2 R)).image (fun v => s(w, v)) ⊆ edgeFinset n G} := by
    intro G ⟨⟨a, ha, b, hb, hne, hwa, hwb⟩, hR⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne⟩, ?_⟩
    intro e he
    rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hwa
    · rcases Finset.mem_insert.mp hv' with rfl | hvR
      · exact hwb
      · exact hR v hvR
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le P _).trans ?_)
  calc ∑ ab ∈ P, (SimpleGraph.binomialRandom (Fin n) pr).real
        {G : SimpleGraph (Fin n) | (insert ab.1 (insert ab.2 R)).image (fun v => s(w, v)) ⊆ edgeFinset n G}
    _ = ∑ _ab ∈ P, (pr : ℝ) ^ (R.card + 2) := by
        refine Finset.sum_congr rfl fun ab hab => ?_
        obtain ⟨hab', hne⟩ := Finset.mem_filter.mp hab
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab'
        have hw' : w ∉ insert ab.1 (insert ab.2 R) := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => hwA (h ▸ ha), fun h => hwB (h ▸ hb), hwR⟩
        have ha_not : ab.1 ∉ insert ab.2 R := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hne, Finset.disjoint_left.mp hAR ha⟩
        have hb_not : ab.2 ∉ R := Finset.disjoint_left.mp hBR hb
        rw [binomialRandom_real_all_edges n pr _ (starEdges_subset_allEdges w _ hw'),
          card_starEdges, Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not]
    _ = (P.card : ℝ) * (pr : ℝ) ^ (R.card + 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((A ×ˢ B).card : ℝ) * (pr : ℝ) ^ (R.card + 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg pr.2.1 _)
        exact_mod_cast Finset.card_filter_le (A ×ˢ B) _
    _ = (A.card : ℝ) * (B.card : ℝ) * (pr : ℝ) ^ (R.card + 2) := by
        rw [Finset.card_product, Nat.cast_mul]

lemma rpow_pr_pow {p q n : ℕ} (hn : 1 ≤ n) (pr : I)
    (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) (k : ℕ) :
    (pr : ℝ) ^ k = (n : ℝ) ^ (-((k : ℝ) * (p : ℝ)) / (q : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [hpr, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
  congr 1; ring

lemma n_mul_pr_pow {p q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (pr : I)
    (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) (k : ℕ) :
    (n : ℝ) * (pr : ℝ) ^ k = (n : ℝ) ^ (((q : ℝ) - (k : ℝ) * (p : ℝ)) / (q : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [rpow_pr_pow hn pr hpr k]
  conv_lhs => enter [1]; rw [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add hn_pos]
  congr 1; field_simp; ring

/-! ## Part 2: `GoodMaxDeg`, `GoodIsoV`, `GoodDegV` -/

/-- Maximum degree bound: every vertex has degree `≤ 4 * n^{(q-p)/q}`. -/
def GoodMaxDeg (p q n : ℕ) (E : Finset (Sym2 (Fin n))) : Prop :=
  ∀ v : Fin n, ((Finset.univ.filter fun w => s(v, w) ∈ E).card : ℝ) ≤
    4 * (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ))

lemma prob_not_GoodMaxDeg_le {p q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (pr : I)
    (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) | ¬ GoodMaxDeg p q n (edgeFinset n G)} ≤
      (n : ℝ) * Real.exp (-((n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)))) := by
  have hsub : {G : SimpleGraph (Fin n) | ¬ GoodMaxDeg p q n (edgeFinset n G)} ⊆
      ⋃ v ∈ (Finset.univ : Finset (Fin n)),
        {G : SimpleGraph (Fin n) |
          4 * (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)) ≤
            ((Finset.univ.filter fun w => s(v, w) ∈ edgeFinset n G).card : ℝ)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, GoodMaxDeg, not_forall, not_le] at hG
    obtain ⟨v, hv⟩ := hG
    exact Set.mem_biUnion (Finset.mem_univ v) (le_of_lt hv)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le Finset.univ _).trans ?_)
  calc ∑ v ∈ (Finset.univ : Finset (Fin n)),
        (SimpleGraph.binomialRandom (Fin n) pr).real
          {G | 4 * (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)) ≤
            ((Finset.univ.filter fun w => s(v, w) ∈ edgeFinset n G).card : ℝ)}
    _ ≤ ∑ _v ∈ (Finset.univ : Finset (Fin n)),
          Real.exp (-((n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)))) := by
        refine Finset.sum_le_sum fun v _ => ?_
        let s : Finset (Fin n) := Finset.univ.erase v
        let U : Fin n → Finset (Sym2 (Fin n)) := fun w => {s(v, w)}
        have hU : ∀ w ∈ s, U w ⊆ allEdges n := by
          intro w hw e he
          rw [Finset.mem_singleton.mp he, allEdges, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Sym2.mk_isDiag_iff]
          exact (Finset.mem_erase.mp hw).1.symm
        have hdisj : (s : Set (Fin n)).PairwiseDisjoint U := by
          intro w1 _ w2 _ hne
          rw [Function.onFun, Finset.disjoint_singleton]
          intro heq; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne rfl
          · exact hne rfl
        let P : Fin n → Finset (Sym2 (Fin n)) → Prop := fun w E => s(v, w) ∈ E
        have hcard_eq : ∀ G : SimpleGraph (Fin n),
            (Finset.univ.filter fun w => s(v, w) ∈ edgeFinset n G) =
              s.filter (fun w => P w (edgeFinset n G ∩ U w)) := by
          intro G; ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, Finset.mem_erase, P, U,
            Finset.mem_inter, Finset.mem_singleton, and_true]
          constructor
          · intro hmem
            refine ⟨?_, hmem⟩
            intro hEq; subst hEq
            have := (Finset.mem_filter.mp (edgeFinset_subset_allEdges n G hmem)).2
            exact this (Sym2.mk_isDiag_iff.mpr rfl)
          · exact And.right
        have hset_eq : {G : SimpleGraph (Fin n) |
            4 * (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)) ≤
              ((Finset.univ.filter fun w => s(v, w) ∈ edgeFinset n G).card : ℝ)} =
            {G | 4 * (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)) ≤
              ((s.filter (fun w => P w (edgeFinset n G ∩ U w))).card : ℝ)} := by
          ext G; simp only [Set.mem_ofPred_eq, hcard_eq G]
        rw [hset_eq]
        have hsum : ∑ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real
            {G | P w (edgeFinset n G ∩ U w)} ≤ (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)) := by
          have heach : ∀ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real
              {G | P w (edgeFinset n G ∩ U w)} = (pr : ℝ) := by
            intro w hw
            have h1 : {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ U w)} =
                {G | U w ⊆ edgeFinset n G} := by
              ext G; simp [P, U]
            rw [h1, binomialRandom_real_all_edges n pr (U w) (hU w hw)]
            simp [U]
          rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
          have hs_le : (s.card : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (Finset.card_le_univ s).trans (by simp)
          calc (s.card : ℝ) * (pr : ℝ)
            _ ≤ (n : ℝ) * (pr : ℝ) := mul_le_mul_of_nonneg_right hs_le pr.2.1
            _ = (n : ℝ) * (pr : ℝ) ^ 1 := by rw [pow_one]
            _ = (n : ℝ) ^ (((q : ℝ) - (1 : ℕ) * (p : ℝ)) / (q : ℝ)) := n_mul_pr_pow hq hn pr hpr 1
            _ = (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)) := by norm_num
        have hc := chernoff_upper_four_mu n pr s U hU hdisj P
          (4 * (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)))
          ((n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ))) hsum le_rfl
        refine hc.trans (Real.exp_le_exp.mpr ?_)
        ring_nf; exact le_rfl
    _ = (n : ℝ) * Real.exp (-((n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Edges inside `VsetH2`: at most `(3 / 8) * mVH2`. -/
noncomputable def GoodIsoV (p q n : ℕ) (E : Finset (Sym2 (Fin n))) : Prop :=
  (((allEdges n).filter fun e => e ∈ E ∧ ∀ v ∈ e, v ∈ VsetH2 p q n).card : ℝ) ≤
    (3 : ℝ) / 8 * (mVH2 p q n : ℝ)

lemma prob_not_GoodIsoV_le {p q n : ℕ} (_hq : 1 ≤ q) (hn : 1 ≤ n) (pr : I)
    (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    (hnpq : (32 : ℝ) ≤ (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) | ¬ GoodIsoV p q n (edgeFinset n G)} ≤
      Real.exp (-(1 : ℝ) / 128 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) := by
  let s : Finset (Sym2 (Fin n)) := (allEdges n).filter (fun e => ∀ v ∈ e, v ∈ VsetH2 p q n)
  let U : Sym2 (Fin n) → Finset (Sym2 (Fin n)) := fun e => {e}
  have hU : ∀ e ∈ s, U e ⊆ allEdges n := by
    intro e he; exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp he).1
  have hdisj : (s : Set (Sym2 (Fin n))).PairwiseDisjoint U := by
    intro e1 _ e2 _ hne; exact Finset.disjoint_singleton.mpr hne
  let P : Sym2 (Fin n) → Finset (Sym2 (Fin n)) → Prop := fun e E => e ∈ E
  have hsub : {G : SimpleGraph (Fin n) | ¬ GoodIsoV p q n (edgeFinset n G)} ⊆
      {G | (3 : ℝ) / 8 * (mVH2 p q n : ℝ) ≤
        ((s.filter (fun e => P e (edgeFinset n G ∩ U e))).card : ℝ)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, GoodIsoV, not_le] at hG
    have heq : (allEdges n).filter (fun e => e ∈ edgeFinset n G ∧ ∀ v ∈ e, v ∈ VsetH2 p q n) =
        s.filter (fun e => P e (edgeFinset n G ∩ U e)) := by
      ext e; simp [s, P, U]; tauto
    simp only [Set.mem_ofPred_eq]; rw [← heq]; exact le_of_lt hG
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  have ht : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc := binomialRandom_real_chernoff_upper n pr s U hU hdisj P (Real.log 2)
    ((3 : ℝ) / 8 * (mVH2 p q n : ℝ)) ht
  refine hc.trans (Real.exp_le_exp.mpr ?_)
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  -- Bound `∑ e ∈ s, P(e ∈ E) = s.card * pr ≤ (1/32) * n^{p/q}`
  have hs_card : (s.card : ℝ) ≤ (mVH2 p q n : ℝ) ^ 2 / 2 := by
    have hsub_s : s ⊆ (VsetH2 p q n).offDiag.image (fun uv => s(uv.1, uv.2)) := by
      intro e he
      obtain ⟨he_all, he_V⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by
          intro h; exact (Finset.mem_filter.mp he_all).2 (Sym2.mk_isDiag_iff.mpr h)
        exact Finset.mem_image.mpr ⟨(u, v),
          Finset.mem_offDiag.mpr ⟨he_V u (Sym2.mem_mk_left u v), he_V v (Sym2.mem_mk_right u v), huv⟩,
          rfl⟩
    -- Each edge `s(u, v)` has two preimages `(u, v)` and `(v, u)` in `offDiag`.
    have h2card : 2 * s.card ≤ (VsetH2 p q n).offDiag.card := by
      have hmap : ∀ e ∈ s, 2 ≤ ((VsetH2 p q n).offDiag.filter (fun uv => s(uv.1, uv.2) = e)).card := by
        intro e he
        obtain ⟨he_all, he_V⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by
            intro h; exact (Finset.mem_filter.mp he_all).2 (Sym2.mk_isDiag_iff.mpr h)
          have hpair : ({(u, v), (v, u)} : Finset (Fin n × Fin n)) ⊆
              (VsetH2 p q n).offDiag.filter (fun uv => s(uv.1, uv.2) = s(u, v)) := by
            intro uv huv_mem
            simp only [Finset.mem_insert, Finset.mem_singleton] at huv_mem
            rw [Finset.mem_filter, Finset.mem_offDiag]
            rcases huv_mem with rfl | rfl
            · exact ⟨⟨he_V u (Sym2.mem_mk_left u v), he_V v (Sym2.mem_mk_right u v), huv⟩, rfl⟩
            · exact ⟨⟨he_V v (Sym2.mem_mk_right u v), he_V u (Sym2.mem_mk_left u v), huv.symm⟩, Sym2.eq_swap⟩
          calc 2 = ({(u, v), (v, u)} : Finset (Fin n × Fin n)).card := by
                rw [Finset.card_pair]; intro h; exact huv (Prod.ext_iff.mp h).1
            _ ≤ _ := Finset.card_le_card hpair
      have hfiber := Finset.card_biUnion (s := s)
        (t := fun e => (VsetH2 p q n).offDiag.filter (fun uv => s(uv.1, uv.2) = e))
        (by
          intro e1 _ e2 _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro uv h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      have hsub_off : s.biUnion (fun e => (VsetH2 p q n).offDiag.filter (fun uv => s(uv.1, uv.2) = e)) ⊆
          (VsetH2 p q n).offDiag := by
        intro uv huv; rcases Finset.mem_biUnion.mp huv with ⟨_, _, h⟩; exact (Finset.mem_filter.mp h).1
      calc 2 * s.card = ∑ _e ∈ s, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ s, ((VsetH2 p q n).offDiag.filter (fun uv => s(uv.1, uv.2) = e)).card :=
            Finset.sum_le_sum hmap
        _ = (s.biUnion (fun e => (VsetH2 p q n).offDiag.filter (fun uv => s(uv.1, uv.2) = e))).card :=
            hfiber.symm
        _ ≤ (VsetH2 p q n).offDiag.card := Finset.card_le_card hsub_off
    have hV_card : (VsetH2 p q n).card ≤ mVH2 p q n := by
      have h1 : (VsetH2 p q n).card ≤ (Finset.range (mVH2 p q n)).card := by
        refine Finset.card_le_card_of_injOn (fun v : Fin n => v.val) ?_ ?_
        · intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
        · intro u _ v _ h; exact Fin.ext h
      simpa using h1
    have hoff_le : (VsetH2 p q n).offDiag.card ≤ mVH2 p q n * mVH2 p q n := by
      calc (VsetH2 p q n).offDiag.card
        _ ≤ (VsetH2 p q n ×ˢ VsetH2 p q n).card :=
            Finset.card_le_card (fun uv h => Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp h).1, (Finset.mem_offDiag.mp h).2.1⟩)
        _ = (VsetH2 p q n).card * (VsetH2 p q n).card := Finset.card_product _ _
        _ ≤ mVH2 p q n * mVH2 p q n := Nat.mul_le_mul hV_card hV_card
    have h2r : (2 : ℝ) * (s.card : ℝ) ≤ (mVH2 p q n : ℝ) ^ 2 := by
      have : 2 * s.card ≤ mVH2 p q n * mVH2 p q n := h2card.trans hoff_le
      have hcast : ((2 * s.card : ℕ) : ℝ) ≤ ((mVH2 p q n * mVH2 p q n : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast
      have hsq : (mVH2 p q n : ℝ) ^ 2 = (mVH2 p q n : ℝ) * (mVH2 p q n : ℝ) := sq _
      linarith
    linarith
  have hmV_le : (mVH2 p q n : ℝ) ≤ (1 : ℝ) / 4 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
    exact Nat.floor_le (by positivity)
  have hmV_ge : (7 : ℝ) / 32 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (mVH2 p q n : ℝ) := by
    unfold mVH2
    have hlt := Nat.lt_floor_add_one ((1 : ℝ) / 4 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)))
    linarith
  have hsum : ∑ e ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real
      {G | P e (edgeFinset n G ∩ U e)} ≤ (1 : ℝ) / 32 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
    have heach : ∀ e ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real
        {G | P e (edgeFinset n G ∩ U e)} = (pr : ℝ) := by
      intro e he
      have h1 : {G : SimpleGraph (Fin n) | P e (edgeFinset n G ∩ U e)} =
          {G | U e ⊆ edgeFinset n G} := by ext G; simp [P, U]
      rw [h1, binomialRandom_real_all_edges n pr (U e) (hU e he)]
      simp [U]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmul_rpow : (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) * (pr : ℝ) = 1 := by
      rw [hpr, ← Real.rpow_add hn_pos]; simp
    calc (s.card : ℝ) * (pr : ℝ)
      _ ≤ ((mVH2 p q n : ℝ) ^ 2 / 2) * (pr : ℝ) := mul_le_mul_of_nonneg_right hs_card pr.2.1
      _ ≤ (((1 : ℝ) / 4 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ 2 / 2) * (pr : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ pr.2.1
          have h1 : (mVH2 p q n : ℝ) ^ 2 ≤ ((1 : ℝ) / 4 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hmV_le 2
          linarith
      _ = (1 : ℝ) / 32 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) * ((n : ℝ) ^ ((p : ℝ) / (q : ℝ)) * (pr : ℝ)) := by ring
      _ = (1 : ℝ) / 32 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by rw [hmul_rpow, mul_one]
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
      have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos ((1 : ℝ) / 2), Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos ((1 : ℝ) / 2)) h1
  nlinarith

/-- Degree into `VsetH2`: every vertex has at most `n^{1/(2q)}` neighbors in `VsetH2`. -/
noncomputable def GoodDegV (p q n : ℕ) (E : Finset (Sym2 (Fin n))) : Prop :=
  ∀ z : Fin n, (((VsetH2 p q n).filter fun v => s(z, v) ∈ E).card : ℝ) ≤
    (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ)))

lemma prob_not_GoodDegV_le {p q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (pr : I)
    (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) | ¬ GoodDegV p q n (edgeFinset n G)} ≤
      (n : ℝ) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ)))) := by
  have hsub : {G : SimpleGraph (Fin n) | ¬ GoodDegV p q n (edgeFinset n G)} ⊆
      ⋃ z ∈ (Finset.univ : Finset (Fin n)),
        {G : SimpleGraph (Fin n) |
          (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) ≤
            (((VsetH2 p q n).filter fun v => s(z, v) ∈ edgeFinset n G).card : ℝ)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, GoodDegV, not_forall, not_le] at hG
    obtain ⟨z, hz⟩ := hG
    exact Set.mem_biUnion (Finset.mem_univ z) (le_of_lt hz)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le Finset.univ _).trans ?_)
  calc ∑ z ∈ (Finset.univ : Finset (Fin n)),
        (SimpleGraph.binomialRandom (Fin n) pr).real
          {G | (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) ≤
            (((VsetH2 p q n).filter fun v => s(z, v) ∈ edgeFinset n G).card : ℝ)}
    _ ≤ ∑ _z ∈ (Finset.univ : Finset (Fin n)),
          Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ)))) := by
        refine Finset.sum_le_sum fun z _ => ?_
        let s : Finset (Fin n) := (VsetH2 p q n).erase z
        let U : Fin n → Finset (Sym2 (Fin n)) := fun v => {s(z, v)}
        have hU : ∀ v ∈ s, U v ⊆ allEdges n := by
          intro v hv e he
          rw [Finset.mem_singleton.mp he, allEdges, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Sym2.mk_isDiag_iff]
          exact (Finset.mem_erase.mp hv).1.symm
        have hdisj : (s : Set (Fin n)).PairwiseDisjoint U := by
          intro v1 _ v2 _ hne
          rw [Function.onFun, Finset.disjoint_singleton]
          intro heq; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne rfl
          · exact hne rfl
        let P : Fin n → Finset (Sym2 (Fin n)) → Prop := fun v E => s(z, v) ∈ E
        have hcard_eq : ∀ G : SimpleGraph (Fin n),
            (VsetH2 p q n).filter (fun v => s(z, v) ∈ edgeFinset n G) =
              s.filter (fun v => P v (edgeFinset n G ∩ U v)) := by
          intro G; ext v
          simp only [Finset.mem_filter, s, Finset.mem_erase, P, U, Finset.mem_inter,
            Finset.mem_singleton, and_true]
          constructor
          · intro ⟨hvV, hmem⟩
            refine ⟨⟨?_, hvV⟩, hmem⟩
            intro hEq; subst hEq
            exact (Finset.mem_filter.mp (edgeFinset_subset_allEdges n G hmem)).2
              (Sym2.mk_isDiag_iff.mpr rfl)
          · exact fun ⟨⟨_, hvV⟩, hmem⟩ => ⟨hvV, hmem⟩
        have hset_eq : {G : SimpleGraph (Fin n) |
            (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) ≤
              (((VsetH2 p q n).filter fun v => s(z, v) ∈ edgeFinset n G).card : ℝ)} =
            {G | (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) ≤
              ((s.filter (fun v => P v (edgeFinset n G ∩ U v))).card : ℝ)} := by
          ext G; simp only [Set.mem_ofPred_eq, hcard_eq G]
        rw [hset_eq]
        have hsum : ∑ v ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real
            {G | P v (edgeFinset n G ∩ U v)} ≤ (1 : ℝ) / 4 := by
          have heach : ∀ v ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real
              {G | P v (edgeFinset n G ∩ U v)} = (pr : ℝ) := by
            intro v hv
            have h1 : {G : SimpleGraph (Fin n) | P v (edgeFinset n G ∩ U v)} =
                {G | U v ⊆ edgeFinset n G} := by ext G; simp [P, U]
            rw [h1, binomialRandom_real_all_edges n pr (U v) (hU v hv)]; simp [U]
          rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
          have hs_le : (s.card : ℝ) ≤ (mVH2 p q n : ℝ) := by
            have h1 : s.card ≤ (VsetH2 p q n).card := Finset.card_le_card (Finset.erase_subset _ _)
            have h2 : (VsetH2 p q n).card ≤ mVH2 p q n := by
              have h3 : (VsetH2 p q n).card ≤ (Finset.range (mVH2 p q n)).card := by
                refine Finset.card_le_card_of_injOn (fun v : Fin n => v.val) ?_ ?_
                · intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
                · intro u _ v _ h; exact Fin.ext h
              simpa using h3
            exact_mod_cast h1.trans h2
          have hmV_le : (mVH2 p q n : ℝ) ≤ (1 : ℝ) / 4 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
            Nat.floor_le (by positivity)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hmul_rpow : (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) * (pr : ℝ) = 1 := by
            rw [hpr, ← Real.rpow_add hn_pos]; simp
          calc (s.card : ℝ) * (pr : ℝ)
            _ ≤ ((1 : ℝ) / 4 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) * (pr : ℝ) :=
                mul_le_mul_of_nonneg_right (hs_le.trans hmV_le) pr.2.1
            _ = (1 : ℝ) / 4 * ((n : ℝ) ^ ((p : ℝ) / (q : ℝ)) * (pr : ℝ)) := by ring
            _ = (1 : ℝ) / 4 := by rw [hmul_rpow, mul_one]
        have ha : 4 * ((1 : ℝ) / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) := by
          norm_num
          exact Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
        have hc := chernoff_upper_four_mu n pr s U hU hdisj P
          ((n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ)))) ((1 : ℝ) / 4) hsum ha
        refine hc.trans (Real.exp_le_exp.mpr ?_)
        ring_nf; exact le_rfl
    _ = (n : ℝ) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## Part 3: `GoodAllLayers` (Upper Bounds for All Branch & Trunk Layers) -/

/-- Upper-bound constant for branch layer `j`. -/
def CB (j : ℕ) : ℝ := (4 : ℝ) ^ (j + 1)

/-- Upper-bound constant for trunk layer `k`. -/
noncomputable def CT (p q k : ℕ) : ℝ := (4 : ℝ) ^ (2 * tx p q + 3 + k)

lemma CB_pos (j : ℕ) : 0 < CB j := by unfold CB; positivity
lemma CT_pos (p q k : ℕ) : 0 < CT p q k := by unfold CT; positivity

/-- Upper bound for branch layers `0..j` of `(r, z)`. -/
noncomputable def GoodBranch (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (z : Fin n)
    (E : Finset (Sym2 (Fin n))) (j : ℕ) : Prop :=
  ∀ m ≤ j, ((layerBSet p q n r z E m).card : ℝ) ≤
    CB m * (n : ℝ) ^ ((betaB p q m : ℝ) / (q : ℝ))

/-- Upper bound for trunk layers `0..k` of `(r, x, y)`. -/
noncomputable def GoodTrunk (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (x y : Fin n)
    (E : Finset (Sym2 (Fin n))) (k : ℕ) : Prop :=
  ∀ m ≤ k, ((trunkSet p q n r x y E m).card : ℝ) ≤
    CT p q m * (n : ℝ) ^ ((betaT p q m : ℝ) / (q : ℝ))

/-- Global upper bound for all branch and trunk layers. -/
noncomputable def GoodAllLayers (p q n : ℕ) (E : Finset (Sym2 (Fin n))) : Prop :=
  (∀ (r : Fin (krH2 p q) → Fin n), Function.Injective r → ∀ z : Fin n, (∀ i, r i ≠ z) →
    GoodBranch p q n r z E (tx p q)) ∧
  (∀ (r : Fin (krH2 p q) → Fin n), Function.Injective r → ∀ x y : Fin n, x ≠ y →
    (∀ i, r i ≠ x) → (∀ i, r i ≠ y) → GoodTrunk p q n r x y E (st p q))

lemma prob_not_GoodBranch_zero_le {p q n : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hn : 1 ≤ n) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (z : Fin n) (hz : ∀ i, r i ≠ z) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) |
        CB 0 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ)) ≤
          ((layerBSet p q n r z (edgeFinset n G) 0).card : ℝ)} ≤
      Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) := by
  let R : Finset (Fin n) := insert z ((slotB p q 0).image r)
  let s : Finset (Fin n) := Finset.univ \ baseVerts1 r z
  let U : Fin n → Finset (Sym2 (Fin n)) := fun w => R.image (fun v => s(w, v))
  have hR_sub : R ⊆ baseVerts1 r z := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self v)
    · rcases Finset.mem_image.mp hv' with ⟨i, _, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i))
  have hU : ∀ w ∈ s, U w ⊆ allEdges n := by
    intro w hw
    exact starEdges_subset_allEdges w R (fun h => (Finset.mem_sdiff.mp hw).2 (hR_sub h))
  have hdisj : (s : Set (Fin n)).PairwiseDisjoint U := by
    intro w1 hw1 w2 hw2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨v1, hv1, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨v2, hv2, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne h1.symm
    · exact (Finset.mem_sdiff.mp hw1).2 (h2 ▸ hR_sub hv2)
  let P : Fin n → Finset (Sym2 (Fin n)) → Prop := fun w E => U w ⊆ E
  have hcard_eq : ∀ G : SimpleGraph (Fin n),
      layerBSet p q n r z (edgeFinset n G) 0 = s.filter (fun w => P w (edgeFinset n G ∩ U w)) := by
    intro G; rw [layerBSet_zero_eq]; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, Finset.mem_sdiff, P,
      Finset.subset_inter_iff, Finset.Subset.rfl, and_true]
    refine and_congr_right fun _ => ?_
    simp only [U, Finset.image_subset_iff]
    constructor
    · intro ⟨hwz, hslot⟩ v hv
      rcases Finset.mem_insert.mp hv with hvz | hv'
      · rw [hvz]; exact hwz
      · rcases Finset.mem_image.mp hv' with ⟨i, hi, rfl⟩; exact hslot i hi
    · intro h
      exact ⟨h z (Finset.mem_insert_self _ _),
        fun i hi => h (r i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r hi))⟩
  have hset_eq : {G : SimpleGraph (Fin n) |
      CB 0 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ)) ≤
        ((layerBSet p q n r z (edgeFinset n G) 0).card : ℝ)} =
      {G | CB 0 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ)) ≤
        ((s.filter (fun w => P w (edgeFinset n G ∩ U w))).card : ℝ)} := by
    ext G; simp only [Set.mem_ofPred_eq, hcard_eq G]
  rw [hset_eq]
  have hR_card : R.card = dB p q 0 + 1 := by
    have hz_not : z ∉ (slotB p q 0).image r := by
      intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact hz i hi
    rw [Finset.card_insert_of_notMem hz_not, Finset.card_image_of_injective _ hr,
      card_slotB (Nat.zero_le _)]
  have hsum : ∑ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real
      {G | P w (edgeFinset n G ∩ U w)} ≤ (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ)) := by
    have heach : ∀ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real
        {G | P w (edgeFinset n G ∩ U w)} = (pr : ℝ) ^ (dB p q 0 + 1) := by
      intro w hw
      have h1 : {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ U w)} =
          {G | U w ⊆ edgeFinset n G} := by ext G; simp [P]
      rw [h1, binomialRandom_real_all_edges n pr (U w) (hU w hw), card_starEdges, hR_card]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
    have hs_le : (s.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ s).trans (by simp)
    have hq_eq : ((q : ℝ) - ((dB p q 0 + 1 : ℕ) : ℝ) * (p : ℝ)) = (betaB p q 0 : ℝ) := by
      have hnat := betaB_zero_eq hp hpq
      have hr : (betaB p q 0 : ℝ) + ((dB p q 0 + 1 : ℕ) : ℝ) * (p : ℝ) = (q : ℝ) := by exact_mod_cast hnat
      linarith
    calc (s.card : ℝ) * (pr : ℝ) ^ (dB p q 0 + 1)
      _ ≤ (n : ℝ) * (pr : ℝ) ^ (dB p q 0 + 1) := mul_le_mul_of_nonneg_right hs_le (pow_nonneg pr.2.1 _)
      _ = (n : ℝ) ^ (((q : ℝ) - ((dB p q 0 + 1 : ℕ) : ℝ) * (p : ℝ)) / (q : ℝ)) :=
          n_mul_pr_pow (by omega) hn pr hpr (dB p q 0 + 1)
      _ = (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ)) := by rw [hq_eq]
  have ha : 4 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ)) ≤
      CB 0 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ)) := by unfold CB; norm_num
  have hc := chernoff_upper_four_mu n pr s U hU hdisj P
    (CB 0 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ)))
    ((n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ))) hsum ha
  refine hc.trans (Real.exp_le_exp.mpr ?_)
  have hb1 : (1 : ℝ) ≤ (betaB p q 0 : ℝ) := by
    have := (betaB_bounds hp hcop (by omega : 0 < p - 1)).1
    exact_mod_cast this
  have hmono : (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤ (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (div_le_div_of_nonneg_right hb1 (Nat.cast_nonneg q))
  have hCB0 : CB 0 = 4 := by unfold CB; norm_num
  rw [hCB0]; linarith

lemma prob_not_GoodBranch_step_le {p q n : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hn : 1 ≤ n) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (z : Fin n) (hz : ∀ i, r i ≠ z) (j : ℕ) (hj : j + 1 ≤ tx p q) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) |
        GoodBranch p q n r z (edgeFinset n G) j ∧
        CB (j + 1) * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)) ≤
          ((layerBSet p q n r z (edgeFinset n G) (j + 1)).card : ℝ)} ≤
      Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) := by
  let Ucut := cutB1 p q n r z j
  let Good : Finset (Sym2 (Fin n)) → Prop := fun Hout => GoodBranch p q n r z Hout j
  let Bad : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop := fun Hout Hin =>
    CB (j + 1) * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)) ≤
      ((layerBSet p q n r z (Hout ∪ Hin) (j + 1)).card : ℝ)
  have hsub_top : {G : SimpleGraph (Fin n) |
      GoodBranch p q n r z (edgeFinset n G) j ∧
      CB (j + 1) * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)) ≤
        ((layerBSet p q n r z (edgeFinset n G) (j + 1)).card : ℝ)} ⊆
      {G | Good (edgeFinset n G \ Ucut (edgeFinset n G)) ∧
        Bad (edgeFinset n G \ Ucut (edgeFinset n G)) (edgeFinset n G ∩ Ucut (edgeFinset n G))} := by
    intro G ⟨hGj, hcard⟩
    have hsplit : (edgeFinset n G \ Ucut (edgeFinset n G)) ∪ (edgeFinset n G ∩ Ucut (edgeFinset n G)) =
        edgeFinset n G := Finset.sdiff_union_inter _ _
    have hG_inv : Good (edgeFinset n G \ Ucut (edgeFinset n G)) := by
      intro m hm
      have heq := (cutB1_selfConsistent r hr z hz j (edgeFinset n G) ∅ (Finset.empty_subset _)).1 m hm
      simp only [Finset.union_empty] at heq
      rw [heq]; exact hGj m hm
    exact ⟨hG_inv, by dsimp only [Bad]; rwa [hsplit]⟩
  refine (measureReal_mono hsub_top (measure_ne_top _ _)).trans ?_
  refine binomialRandom_real_selfConsistent_cut_le n pr Ucut
    (fun E => crossCut_subset_allEdges n _ _)
    (fun E E' hE' => (cutB1_selfConsistent r hr z hz j E E' hE').2)
    Good Bad (Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ))))) (Real.exp_nonneg _) ?_
  intro E0 _ hdisj0 hE0_good
  have hA_eq : ∀ E' ⊆ Ucut E0, layerBSet p q n r z (E0 ∪ E') j = layerBSet p q n r z E0 j := by
    intro E' hE'
    have h := (cutB1_selfConsistent r hr z hz j E0 E' hE').1 j le_rfl
    rwa [Finset.sdiff_eq_self_of_disjoint hdisj0] at h
  have hused_eq : ∀ E' ⊆ Ucut E0, usedB1 p q n r z (E0 ∪ E') j = usedB1 p q n r z E0 j := by
    intro E' hE'
    rw [usedB1_eq_biUnion, usedB1_eq_biUnion]; congr 1
    refine Finset.biUnion_congr rfl fun m hm => ?_
    have h := (cutB1_selfConsistent r hr z hz j E0 E' hE').1 m (by have := Finset.mem_range.mp hm; omega)
    rwa [Finset.sdiff_eq_self_of_disjoint hdisj0] at h
  have hA_card : ((layerBSet p q n r z E0 j).card : ℝ) ≤ CB j * (n : ℝ) ^ ((betaB p q j : ℝ) / (q : ℝ)) :=
    hE0_good j le_rfl
  set A := layerBSet p q n r z E0 j
  set R := (slotB p q (j + 1)).image r
  set s := Finset.univ \ usedB1 p q n r z E0 j
  let U : Fin n → Finset (Sym2 (Fin n)) := fun w => (A ∪ R).image (fun v => s(w, v))
  have hAR_sub : A ∪ R ⊆ usedB1 p q n r z E0 j := by
    intro v hv
    rw [usedB1_eq_biUnion, Finset.mem_union]
    rcases Finset.mem_union.mp hv with hvA | hvR
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), hvA⟩)
    · rcases Finset.mem_image.mp hvR with ⟨i, _, rfl⟩
      exact Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
  have hU_sub_cut : ∀ w ∈ s, U w ⊆ Ucut E0 := by
    intro w hw e he
    rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
    have hwv : w ≠ v := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hAR_sub hv)
    exact (mem_crossCut_iff hwv).mpr (Or.inl ⟨hw, hv⟩)
  have hU : ∀ w ∈ s, U w ⊆ allEdges n := fun w hw => (hU_sub_cut w hw).trans (crossCut_subset_allEdges n _ _)
  have hdisj : (s : Set (Fin n)).PairwiseDisjoint U := by
    intro w1 hw1 w2 hw2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨v1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨v2, hv2, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne h1.symm
    · exact (Finset.mem_sdiff.mp hw1).2 (h2 ▸ hAR_sub hv2)
  let P : Fin n → Finset (Sym2 (Fin n)) → Prop := fun w E =>
    (∃ a ∈ A, s(w, a) ∈ E) ∧ ∀ b ∈ R, s(w, b) ∈ E
  have hsub_ev : {G : SimpleGraph (Fin n) | Bad E0 (edgeFinset n G ∩ Ucut E0)} ⊆
      {G | CB (j + 1) * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)) ≤
        ((s.filter (fun w => P w (edgeFinset n G ∩ U w))).card : ℝ)} := by
    intro G hcard
    dsimp only [Bad, Set.mem_ofPred_eq] at hcard
    refine hcard.trans ?_
    have hEq : layerBSet p q n r z (E0 ∪ (edgeFinset n G ∩ Ucut E0)) (j + 1) =
        s.filter (fun w => P w (edgeFinset n G ∩ U w)) := by
      have hsubI : edgeFinset n G ∩ Ucut E0 ⊆ Ucut E0 := Finset.inter_subset_right
      rw [layerBSet_succ_eq, hused_eq _ hsubI, hA_eq _ hsubI]
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, Finset.mem_sdiff, P]
      refine and_congr_right fun hw_not => ?_
      have hw : w ∈ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_not⟩
      have hedge : ∀ v ∈ A ∪ R,
          s(w, v) ∈ E0 ∪ (edgeFinset n G ∩ Ucut E0) ↔
            s(w, v) ∈ edgeFinset n G ∩ U w := by
        intro v hv
        have hmemU : s(w, v) ∈ U w := Finset.mem_image_of_mem _ hv
        have hmemCut : s(w, v) ∈ Ucut E0 := hU_sub_cut w hw hmemU
        have hnotE0 : s(w, v) ∉ E0 := Finset.disjoint_right.mp hdisj0 hmemCut
        simp only [Finset.mem_union, Finset.mem_inter, hmemCut, hmemU, hnotE0, false_or, and_true]
      constructor
      · intro ⟨⟨a, ha, hwa⟩, hslot⟩
        refine ⟨⟨a, ha, (hedge a (Finset.mem_union_left _ ha)).mp hwa⟩, fun b hb => ?_⟩
        rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
        exact (hedge (r i) (Finset.mem_union_right _ hb)).mp (hslot i hi)
      · intro ⟨⟨a, ha, hwa⟩, hR⟩
        refine ⟨⟨a, ha, (hedge a (Finset.mem_union_left _ ha)).mpr hwa⟩, fun i hi => ?_⟩
        have hri : r i ∈ R := Finset.mem_image_of_mem r hi
        exact (hedge (r i) (Finset.mem_union_right _ hri)).mpr (hR (r i) hri)
    rw [hEq]
  refine (measureReal_mono hsub_ev (measure_ne_top _ _)).trans ?_
  have hAR_disj : Disjoint A R := by
    rw [Finset.disjoint_left]
    intro v hvA hvR
    rcases Finset.mem_image.mp hvR with ⟨i, _, rfl⟩
    exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r z E0 j) hvA
      (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
  have hR_card : R.card = dB p q (j + 1) := by
    rw [Finset.card_image_of_injective _ hr, card_slotB hj]
  have hsum : ∑ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real
      {G | P w (edgeFinset n G ∩ U w)} ≤ CB j * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)) := by
    have heach : ∀ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real
        {G | P w (edgeFinset n G ∩ U w)} ≤ (A.card : ℝ) * (pr : ℝ) ^ (dB p q (j + 1) + 1) := by
      intro w hw
      have hwA : w ∉ A := fun h => (Finset.mem_sdiff.mp hw).2 (hAR_sub (Finset.mem_union_left _ h))
      have hwR : w ∉ R := fun h => (Finset.mem_sdiff.mp hw).2 (hAR_sub (Finset.mem_union_right _ h))
      have hset_w : {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ U w)} =
          {G | (∃ a ∈ A, s(w, a) ∈ edgeFinset n G) ∧ ∀ b ∈ R, s(w, b) ∈ edgeFinset n G} := by
        ext G; simp only [Set.mem_ofPred_eq, P, Finset.mem_inter]
        refine and_congr ?_ ?_
        · exact exists_congr fun a => and_congr_right fun ha =>
            ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_left _ ha)⟩⟩
        · exact forall₂_congr fun b hb =>
            ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_right _ hb)⟩⟩
      rw [hset_w, ← hR_card]
      exact prob_exists_and_all_le pr w A R hwA hwR hAR_disj
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hs_le : (s.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ s).trans (by simp)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hq_eq : (betaB p q j : ℝ) / (q : ℝ) +
        ((q : ℝ) - ((dB p q (j + 1) + 1 : ℕ) : ℝ) * (p : ℝ)) / (q : ℝ) =
        (betaB p q (j + 1) : ℝ) / (q : ℝ) := by
      have hnat := betaB_succ_eq hp hpq (j := j)
      have hr : (betaB p q (j + 1) : ℝ) + ((dB p q (j + 1) + 1 : ℕ) : ℝ) * (p : ℝ) =
          (betaB p q j : ℝ) + (q : ℝ) := by exact_mod_cast hnat
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      field_simp; linarith
    calc (s.card : ℝ) * ((A.card : ℝ) * (pr : ℝ) ^ (dB p q (j + 1) + 1))
      _ = (A.card : ℝ) * ((s.card : ℝ) * (pr : ℝ) ^ (dB p q (j + 1) + 1)) := by ring
      _ ≤ (CB j * (n : ℝ) ^ ((betaB p q j : ℝ) / (q : ℝ))) *
            ((n : ℝ) * (pr : ℝ) ^ (dB p q (j + 1) + 1)) := by
          refine mul_le_mul hA_card (mul_le_mul_of_nonneg_right hs_le (pow_nonneg pr.2.1 _))
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg pr.2.1 _)) (mul_nonneg (CB_pos j).le (by positivity))
      _ = CB j * ((n : ℝ) ^ ((betaB p q j : ℝ) / (q : ℝ)) *
            (n : ℝ) ^ (((q : ℝ) - ((dB p q (j + 1) + 1 : ℕ) : ℝ) * (p : ℝ)) / (q : ℝ))) := by
          rw [n_mul_pr_pow (by omega) hn pr hpr]; ring
      _ = CB j * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)) := by
          rw [← Real.rpow_add hn_pos, hq_eq]
  have ha : 4 * (CB j * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ))) ≤
      CB (j + 1) * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)) := by
    unfold CB; rw [pow_succ']; ring_nf; exact le_rfl
  have hc := chernoff_upper_four_mu n pr s U hU hdisj P
    (CB (j + 1) * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)))
    (CB j * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ))) hsum ha
  refine hc.trans (Real.exp_le_exp.mpr ?_)
  have hj_lt : j + 1 < p - 1 := lt_of_le_of_lt hj (tx_lt hp hcop)
  have hb1 : (1 : ℝ) ≤ (betaB p q (j + 1) : ℝ) := by
    exact_mod_cast (betaB_bounds hp hcop hj_lt).1
  have hmono : (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤ (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (div_le_div_of_nonneg_right hb1 (Nat.cast_nonneg q))
  have hCB_ge : (4 : ℝ) ≤ CB (j + 1) := by
    unfold CB
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (4 : ℝ) ^ (j + 1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hnr_nn : 0 ≤ (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)) := by positivity
  nlinarith

lemma prob_not_GoodBranch_le {p q n : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hn : 1 ≤ n) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (z : Fin n) (hz : ∀ i, r i ≠ z) :
    ∀ j ≤ tx p q,
      (SimpleGraph.binomialRandom (Fin n) pr).real
        {G : SimpleGraph (Fin n) | ¬ GoodBranch p q n r z (edgeFinset n G) j} ≤
        ((j + 1 : ℕ) : ℝ) * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ))))
  | 0, _ => by
      have hsub : {G : SimpleGraph (Fin n) | ¬ GoodBranch p q n r z (edgeFinset n G) 0} ⊆
          {G | CB 0 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ)) ≤
            ((layerBSet p q n r z (edgeFinset n G) 0).card : ℝ)} := by
        intro G hG
        simp only [Set.mem_ofPred_eq, GoodBranch, not_forall, not_le] at hG
        obtain ⟨m, hm, hlt⟩ := hG
        have hm0 : m = 0 := by omega
        subst hm0; exact le_of_lt hlt
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
      simpa using prob_not_GoodBranch_zero_le hp hpq hcop hn pr hpr r hr z hz
  | j + 1, hj => by
      have ih := prob_not_GoodBranch_le hp hpq hcop hn pr hpr r hr z hz j (by omega)
      have hstep := prob_not_GoodBranch_step_le hp hpq hcop hn pr hpr r hr z hz j hj
      have hsub : {G : SimpleGraph (Fin n) | ¬ GoodBranch p q n r z (edgeFinset n G) (j + 1)} ⊆
          {G | ¬ GoodBranch p q n r z (edgeFinset n G) j} ∪
          {G | GoodBranch p q n r z (edgeFinset n G) j ∧
            CB (j + 1) * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)) ≤
              ((layerBSet p q n r z (edgeFinset n G) (j + 1)).card : ℝ)} := by
        intro G hG
        by_cases hGj : GoodBranch p q n r z (edgeFinset n G) j
        · refine Or.inr ⟨hGj, ?_⟩
          simp only [Set.mem_ofPred_eq, GoodBranch, not_forall, not_le] at hG
          obtain ⟨m, hm, hlt⟩ := hG
          have hmeq : m = j + 1 := by
            by_contra hne
            exact absurd (hGj m (by omega)) (not_le_of_gt hlt)
          subst hmeq; exact le_of_lt hlt
        · exact Or.inl hGj
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans ?_)
      have hadd := add_le_add ih hstep
      have hcast : ((j + 1 : ℕ) : ℝ) * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) +
          Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) =
          ((j + 1 + 1 : ℕ) : ℝ) * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) := by
        push_cast; ring
      linarith [hadd, hcast]

lemma mem_allUsedBF_iff {p q n : ℕ} (r : Fin (krH2 p q) → Fin n)
    (F : Finset (Sym2 (Fin n))) (E : Finset (Sym2 (Fin n))) (j : ℕ) (v : Fin n) :
    v ∈ allUsedBF p q n r F E j ↔
      v ∈ suppVertsF r F ∨ ∃ z ∈ endVertsF F, ∃ m < j, v ∈ layerBSet p q n r z E m := by
  cases j with
  | zero => simp [allUsedBF]
  | succ j' =>
      simp only [allUsedBF, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]

lemma prob_not_GoodTrunk_zero_le {p q n : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hn : 1 ≤ n) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (x y : Fin n) (hxy : x ≠ y) (hx : ∀ i, r i ≠ x) (hy : ∀ i, r i ≠ y) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) |
        GoodBranch p q n r x (edgeFinset n G) (tx p q) ∧
        GoodBranch p q n r y (edgeFinset n G) (tx p q) ∧
        CT p q 0 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)) ≤
          ((trunkSet p q n r x y (edgeFinset n G) 0).card : ℝ)} ≤
      Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) := by
  let F : Finset (Sym2 (Fin n)) := {s(x, y)}
  have hFdiag : ∀ e ∈ F, ¬ e.IsDiag := by
    intro e he; rw [Finset.mem_singleton.mp he, Sym2.mk_isDiag_iff]; exact hxy
  have hFr : ∀ e ∈ F, ∀ i, r i ∉ e := by
    intro e he i; rw [Finset.mem_singleton.mp he, Sym2.mem_iff]
    rintro (h | h); exact hx i h; exact hy i h
  have hxF : x ∈ endVertsF F :=
    Finset.mem_biUnion.mpr ⟨s(x, y), Finset.mem_singleton_self _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left x y⟩⟩
  have hyF : y ∈ endVertsF F :=
    Finset.mem_biUnion.mpr ⟨s(x, y), Finset.mem_singleton_self _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right x y⟩⟩
  have hendF : endVertsF F = {x, y} := by
    ext v; simp only [endVertsF, F, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left,
      Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff, Finset.mem_insert]
  have hsupp_eq : suppVertsF r F = baseVerts2 r x y := by
    ext v; simp only [suppVertsF, baseVerts2, F, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_singleton, exists_eq_left, Finset.mem_filter, Finset.mem_univ, true_and,
      Sym2.mem_iff, Finset.mem_insert]
  have hused_eq_B2 : ∀ E, allUsedBF p q n r F E (tx p q + 1) = usedB2 p q n r x y E := by
    intro E; ext v
    rw [mem_allUsedBF_iff, hsupp_eq, hendF]
    simp only [usedB2, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_range]
    constructor
    · intro h
      rcases h with hbase | ⟨z, hz, m, hm, hv⟩
      · exact Or.inl hbase
      · rcases hz with rfl | rfl
        · exact Or.inr ⟨m, hm, Or.inl hv⟩
        · exact Or.inr ⟨m, hm, Or.inr hv⟩
    · intro h
      rcases h with hbase | ⟨m, hm, hv⟩
      · exact Or.inl hbase
      · rcases hv with hv | hv
        · exact Or.inr ⟨x, Or.inl rfl, m, hm, hv⟩
        · exact Or.inr ⟨y, Or.inr rfl, m, hm, hv⟩
  let Ucut := cutTF0 p q n r F
  let Good : Finset (Sym2 (Fin n)) → Prop := fun Hout =>
    GoodBranch p q n r x Hout (tx p q) ∧ GoodBranch p q n r y Hout (tx p q)
  let Bad : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop := fun Hout Hin =>
    CT p q 0 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)) ≤
      ((trunkSet p q n r x y (Hout ∪ Hin) 0).card : ℝ)
  have hsub_top : {G : SimpleGraph (Fin n) |
      GoodBranch p q n r x (edgeFinset n G) (tx p q) ∧
      GoodBranch p q n r y (edgeFinset n G) (tx p q) ∧
      CT p q 0 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)) ≤
        ((trunkSet p q n r x y (edgeFinset n G) 0).card : ℝ)} ⊆
      {G | Good (edgeFinset n G \ Ucut (edgeFinset n G)) ∧
        Bad (edgeFinset n G \ Ucut (edgeFinset n G)) (edgeFinset n G ∩ Ucut (edgeFinset n G))} := by
    intro G ⟨hGx, hGy, hcard⟩
    have hsplit : (edgeFinset n G \ Ucut (edgeFinset n G)) ∪ (edgeFinset n G ∩ Ucut (edgeFinset n G)) =
        edgeFinset n G := Finset.sdiff_union_inter _ _
    have hsc0 := (cutTF0_selfConsistent r hr F hFr (edgeFinset n G) ∅ (Finset.empty_subset _)).1
    refine ⟨⟨fun m hm => ?_, fun m hm => ?_⟩, by dsimp only [Bad]; rwa [hsplit]⟩
    · have heq := hsc0 x hxF m hm; simp only [Finset.union_empty] at heq; rw [heq]; exact hGx m hm
    · have heq := hsc0 y hyF m hm; simp only [Finset.union_empty] at heq; rw [heq]; exact hGy m hm
  refine (measureReal_mono hsub_top (measure_ne_top _ _)).trans ?_
  refine binomialRandom_real_selfConsistent_cut_le n pr Ucut
    (fun E => crossCut_subset_allEdges n _ _)
    (fun E E' hE' => (cutTF0_selfConsistent r hr F hFr E E' hE').2)
    Good Bad (Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ))))) (Real.exp_nonneg _) ?_
  intro E0 _ hdisj0 ⟨hGx, hGy⟩
  have hlayer_inv : ∀ E' ⊆ Ucut E0, ∀ z ∈ endVertsF F, ∀ m ≤ tx p q,
      layerBSet p q n r z (E0 ∪ E') m = layerBSet p q n r z E0 m := by
    intro E' hE' z hz m hm
    have h := (cutTF0_selfConsistent r hr F hFr E0 E' hE').1 z hz m hm
    rwa [Finset.sdiff_eq_self_of_disjoint hdisj0] at h
  have hAx_card : ((layerBSet p q n r x E0 (tx p q)).card : ℝ) ≤
      CB (tx p q) * (n : ℝ) ^ ((betaB p q (tx p q) : ℝ) / (q : ℝ)) := hGx (tx p q) le_rfl
  have hAy_card : ((layerBSet p q n r y E0 (tx p q)).card : ℝ) ≤
      CB (tx p q) * (n : ℝ) ^ ((betaB p q (tx p q) : ℝ) / (q : ℝ)) := hGy (tx p q) le_rfl
  set Ax := (layerBSet p q n r x E0 (tx p q)).filter (fun a => a ≠ y ∧ ∀ m < tx p q, a ∉ layerBSet p q n r y E0 m)
  set Ay := (layerBSet p q n r y E0 (tx p q)).filter (fun b => b ≠ x ∧ ∀ m < tx p q, b ∉ layerBSet p q n r x E0 m)
  have hAx_sub : Ax ⊆ layerBSet p q n r x E0 (tx p q) := Finset.filter_subset _ _
  have hAy_sub : Ay ⊆ layerBSet p q n r y E0 (tx p q) := Finset.filter_subset _ _
  have hAx_card' : (Ax.card : ℝ) ≤ CB (tx p q) * (n : ℝ) ^ ((betaB p q (tx p q) : ℝ) / (q : ℝ)) :=
    (Nat.cast_le.mpr (Finset.card_le_card hAx_sub)).trans hAx_card
  have hAy_card' : (Ay.card : ℝ) ≤ CB (tx p q) * (n : ℝ) ^ ((betaB p q (tx p q) : ℝ) / (q : ℝ)) :=
    (Nat.cast_le.mpr (Finset.card_le_card hAy_sub)).trans hAy_card
  set R := (slotT p q 0).image r
  set s := Finset.univ \ usedB2 p q n r x y E0
  let U : Fin n → Finset (Sym2 (Fin n)) := fun w => ((Ax ∪ Ay) ∪ R).image (fun v => s(w, v))
  have hAB_sub : (Ax ∪ Ay) ∪ R ⊆ usedB2 p q n r x y E0 := by
    intro v hv
    rw [usedB2, Finset.mem_union]
    rcases Finset.mem_union.mp hv with hvAB | hvR
    · refine Or.inr (Finset.mem_biUnion.mpr ⟨tx p q, Finset.mem_range.mpr (by omega), ?_⟩)
      rcases Finset.mem_union.mp hvAB with hvx | hvy
      · exact Finset.mem_union_left _ (hAx_sub hvx)
      · exact Finset.mem_union_right _ (hAy_sub hvy)
    · rcases Finset.mem_image.mp hvR with ⟨i, _, rfl⟩
      exact Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
  have hU_sub_cut : ∀ w ∈ s, U w ⊆ Ucut E0 := by
    intro w hw e he
    rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
    have hwv : w ≠ v := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hAB_sub hv)
    refine (mem_crossCut_iff hwv).mpr (Or.inl ⟨?_, ?_⟩)
    · rw [hused_eq_B2]; exact hw
    · rcases Finset.mem_union.mp hv with hvAB | hvR
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
        · rw [hused_eq_B2]; exact hAB_sub (Finset.mem_union_left _ hvAB)
        · intro hmem
          rw [mem_allUsedBF_iff, hsupp_eq, hendF] at hmem
          simp only [baseVerts2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases Finset.mem_union.mp hvAB with hvx | hvy
          · obtain ⟨hvxL, hvy_ne, hv_noty⟩ := Finset.mem_filter.mp hvx
            rcases hmem with (hr_m | hvx_eq | hvy_eq) | ⟨z, hzx_eq | hzy_eq, m, hm, hvm⟩
            · exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r x E0 (tx p q)) hvxL
                (Finset.mem_union_left _ hr_m)
            · exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r x E0 (tx p q)) hvxL
                (Finset.mem_union_right _ (Finset.mem_singleton.mpr hvx_eq))
            · exact hvy_ne hvy_eq
            · exact Finset.disjoint_left.mp (layerBSet_disjoint_lt r x E0 hm) hvxL (hzx_eq ▸ hvm)
            · exact hv_noty m hm (hzy_eq ▸ hvm)
          · obtain ⟨hvyL, hvx_ne, hv_notx⟩ := Finset.mem_filter.mp hvy
            rcases hmem with (hr_m | hvx_eq | hvy_eq) | ⟨z, hzx_eq | hzy_eq, m, hm, hvm⟩
            · exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r y E0 (tx p q)) hvyL
                (Finset.mem_union_left _ hr_m)
            · exact hvx_ne hvx_eq
            · exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r y E0 (tx p q)) hvyL
                (Finset.mem_union_right _ (Finset.mem_singleton.mpr hvy_eq))
            · exact hv_notx m hm (hzx_eq ▸ hvm)
            · exact Finset.disjoint_left.mp (layerBSet_disjoint_lt r y E0 hm) hvyL (hzy_eq ▸ hvm)
      · exact Finset.mem_union_right _ hvR
  have hU : ∀ w ∈ s, U w ⊆ allEdges n := fun w hw => (hU_sub_cut w hw).trans (crossCut_subset_allEdges n _ _)
  have hdisj : (s : Set (Fin n)).PairwiseDisjoint U := by
    intro w1 hw1 w2 hw2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨v1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨v2, hv2, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne h1.symm
    · exact (Finset.mem_sdiff.mp hw1).2 (h2 ▸ hAB_sub hv2)
  let P : Fin n → Finset (Sym2 (Fin n)) → Prop := fun w E =>
    (∃ a ∈ Ax, ∃ b ∈ Ay, a ≠ b ∧ s(w, a) ∈ E ∧ s(w, b) ∈ E) ∧ ∀ c ∈ R, s(w, c) ∈ E
  have hsub_ev : {G : SimpleGraph (Fin n) | Bad E0 (edgeFinset n G ∩ Ucut E0)} ⊆
      {G | CT p q 0 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)) ≤
        ((s.filter (fun w => P w (edgeFinset n G ∩ U w))).card : ℝ)} := by
    intro G hcard
    dsimp only [Bad, Set.mem_ofPred_eq] at hcard
    refine hcard.trans ?_
    have hsubI : edgeFinset n G ∩ Ucut E0 ⊆ Ucut E0 := Finset.inter_subset_right
    have hused2 : usedB2 p q n r x y (E0 ∪ (edgeFinset n G ∩ Ucut E0)) =
        usedB2 p q n r x y E0 := by
      unfold usedB2; congr 1
      refine Finset.biUnion_congr rfl fun m hm => by
        have hm' := Finset.mem_range.mp hm
        rw [hlayer_inv _ hsubI x hxF m (by omega), hlayer_inv _ hsubI y hyF m (by omega)]
    have hEq : trunkSet p q n r x y (E0 ∪ (edgeFinset n G ∩ Ucut E0)) 0 =
        s.filter (fun w => P w (edgeFinset n G ∩ U w)) := by
      rw [trunkSet_zero_eq, hused2, hlayer_inv _ hsubI x hxF (tx p q) le_rfl,
        hlayer_inv _ hsubI y hyF (tx p q) le_rfl]
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, Finset.mem_sdiff, P]
      refine and_congr_right fun hw_not => ?_
      have hw : w ∈ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_not⟩
      have hedge : ∀ v ∈ (Ax ∪ Ay) ∪ R,
          s(w, v) ∈ E0 ∪ (edgeFinset n G ∩ Ucut E0) ↔
            s(w, v) ∈ edgeFinset n G ∩ U w := by
        intro v hv
        have hmemU : s(w, v) ∈ U w := Finset.mem_image_of_mem _ hv
        have hmemCut : s(w, v) ∈ Ucut E0 := hU_sub_cut w hw hmemU
        have hnotE0 : s(w, v) ∉ E0 := Finset.disjoint_right.mp hdisj0 hmemCut
        simp only [Finset.mem_union, Finset.mem_inter, hmemCut, hmemU, hnotE0, false_or, and_true]
      constructor
      · intro ⟨⟨a, ha, b, hb, hne, hay, ham, hbx, hbm, hwa, hwb⟩, hslot⟩
        have ha' : a ∈ Ax := Finset.mem_filter.mpr ⟨ha, hay, fun m hm => by
          rw [← hlayer_inv _ hsubI y hyF m (by omega)]; exact ham m hm⟩
        have hb' : b ∈ Ay := Finset.mem_filter.mpr ⟨hb, hbx, fun m hm => by
          rw [← hlayer_inv _ hsubI x hxF m (by omega)]; exact hbm m hm⟩
        refine ⟨⟨a, ha', b, hb', hne,
          (hedge a (Finset.mem_union_left _ (Finset.mem_union_left _ ha'))).mp hwa,
          (hedge b (Finset.mem_union_left _ (Finset.mem_union_right _ hb'))).mp hwb⟩, fun c hc => ?_⟩
        rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
        exact (hedge (r i) (Finset.mem_union_right _ hc)).mp (hslot i hi)
      · intro ⟨⟨a, ha', b, hb', hne, hwa, hwb⟩, hR⟩
        obtain ⟨ha, hay, ham⟩ := Finset.mem_filter.mp ha'
        obtain ⟨hb, hbx, hbm⟩ := Finset.mem_filter.mp hb'
        refine ⟨⟨a, ha, b, hb, hne, hay, fun m hm => by
            rw [hlayer_inv _ hsubI y hyF m (by omega)]; exact ham m hm,
          hbx, fun m hm => by
            rw [hlayer_inv _ hsubI x hxF m (by omega)]; exact hbm m hm,
          (hedge a (Finset.mem_union_left _ (Finset.mem_union_left _ ha'))).mpr hwa,
          (hedge b (Finset.mem_union_left _ (Finset.mem_union_right _ hb'))).mpr hwb⟩, fun i hi => ?_⟩
        have hri : r i ∈ R := Finset.mem_image_of_mem r hi
        exact (hedge (r i) (Finset.mem_union_right _ hri)).mpr (hR (r i) hri)
    rw [hEq]
  refine (measureReal_mono hsub_ev (measure_ne_top _ _)).trans ?_
  have hAxR : Disjoint Ax R := by
    rw [Finset.disjoint_left]; intro v hvA hvR
    rcases Finset.mem_image.mp hvR with ⟨i, _, rfl⟩
    exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r x E0 (tx p q)) (hAx_sub hvA)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
  have hAyR : Disjoint Ay R := by
    rw [Finset.disjoint_left]; intro v hvA hvR
    rcases Finset.mem_image.mp hvR with ⟨i, _, rfl⟩
    exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r y E0 (tx p q)) (hAy_sub hvA)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
  have hR_card : R.card = dT p q 0 := by
    rw [Finset.card_image_of_injective _ hr, card_slotT (Nat.zero_le _)]
  have hsum : ∑ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real
      {G | P w (edgeFinset n G ∩ U w)} ≤
      CB (tx p q) * CB (tx p q) * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)) := by
    have heach : ∀ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real
        {G | P w (edgeFinset n G ∩ U w)} ≤
          (Ax.card : ℝ) * (Ay.card : ℝ) * (pr : ℝ) ^ (dT p q 0 + 2) := by
      intro w hw
      have hwAx : w ∉ Ax := fun h => (Finset.mem_sdiff.mp hw).2 (hAB_sub (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hwAy : w ∉ Ay := fun h => (Finset.mem_sdiff.mp hw).2 (hAB_sub (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hwR : w ∉ R := fun h => (Finset.mem_sdiff.mp hw).2 (hAB_sub (Finset.mem_union_right _ h))
      have hset_w : {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ U w)} =
          {G | (∃ a ∈ Ax, ∃ b ∈ Ay, a ≠ b ∧ s(w, a) ∈ edgeFinset n G ∧ s(w, b) ∈ edgeFinset n G) ∧
            ∀ c ∈ R, s(w, c) ∈ edgeFinset n G} := by
        ext G; simp only [Set.mem_ofPred_eq, P, Finset.mem_inter]
        refine and_congr ?_ ?_
        · exact exists_congr fun a => and_congr_right fun ha =>
            exists_congr fun b => and_congr_right fun hb =>
              and_congr_right fun _ => and_congr
                ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha))⟩⟩
                ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_right _ hb))⟩⟩
        · exact forall₂_congr fun c hc =>
            ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_right _ hc)⟩⟩
      rw [hset_w, ← hR_card]
      exact prob_exists_pair_and_all_le pr w Ax Ay R hwAx hwAy hwR hAxR hAyR
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hs_le : (s.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ s).trans (by simp)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hq_eq : (betaB p q (tx p q) : ℝ) / (q : ℝ) + (betaB p q (tx p q) : ℝ) / (q : ℝ) +
        ((q : ℝ) - ((dT p q 0 + 2 : ℕ) : ℝ) * (p : ℝ)) / (q : ℝ) =
        (betaT p q 0 : ℝ) / (q : ℝ) := by
      have htx_eq : (betaB p q (tx p q) : ℝ) = (p : ℝ) - 1 := by
        rw [betaB_tx hp hcop]
        have hp1 : (p - 1 : ℕ) + 1 = p := by omega
        have hr : (((p - 1 : ℕ) + 1 : ℕ) : ℝ) = (p : ℝ) := by exact_mod_cast hp1
        push_cast at hr; linarith
      have hT0 := betaT_zero_eq hp hpq
      have hT0r : ((betaT p q 0 + dT p q 0 * p : ℕ) : ℝ) = ((q - 2 : ℕ) : ℝ) := by exact_mod_cast hT0
      have hq2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
        have h : (q - 2) + 2 = q := by omega
        have hr : (((q - 2) + 2 : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast h
        push_cast at hr; linarith
      push_cast at hT0r; rw [hq2] at hT0r
      have hdT2 : ((dT p q 0 + 2 : ℕ) : ℝ) = (dT p q 0 : ℝ) + 2 := by push_cast; ring
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      rw [htx_eq, hdT2]; field_simp; linarith
    calc (s.card : ℝ) * ((Ax.card : ℝ) * (Ay.card : ℝ) * (pr : ℝ) ^ (dT p q 0 + 2))
      _ = ((Ax.card : ℝ) * (Ay.card : ℝ)) * ((s.card : ℝ) * (pr : ℝ) ^ (dT p q 0 + 2)) := by ring
      _ ≤ ((CB (tx p q) * (n : ℝ) ^ ((betaB p q (tx p q) : ℝ) / (q : ℝ))) *
            (CB (tx p q) * (n : ℝ) ^ ((betaB p q (tx p q) : ℝ) / (q : ℝ)))) *
            ((n : ℝ) * (pr : ℝ) ^ (dT p q 0 + 2)) := by
          refine mul_le_mul (mul_le_mul hAx_card' hAy_card' (Nat.cast_nonneg _) (mul_nonneg (CB_pos _).le (by positivity)))
            (mul_le_mul_of_nonneg_right hs_le (pow_nonneg pr.2.1 _))
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg pr.2.1 _))
            (mul_nonneg (mul_nonneg (CB_pos _).le (by positivity)) (mul_nonneg (CB_pos _).le (by positivity)))
      _ = CB (tx p q) * CB (tx p q) *
            (((n : ℝ) ^ ((betaB p q (tx p q) : ℝ) / (q : ℝ)) *
              (n : ℝ) ^ ((betaB p q (tx p q) : ℝ) / (q : ℝ))) *
             (n : ℝ) ^ (((q : ℝ) - ((dT p q 0 + 2 : ℕ) : ℝ) * (p : ℝ)) / (q : ℝ))) := by
          rw [n_mul_pr_pow (by omega) hn pr hpr]; ring
      _ = CB (tx p q) * CB (tx p q) * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, hq_eq]
  have ha : 4 * (CB (tx p q) * CB (tx p q) * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ))) ≤
      CT p q 0 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)) := by
    unfold CT CB
    have hpow : 4 * ((4 : ℝ) ^ (tx p q + 1) * (4 : ℝ) ^ (tx p q + 1)) = (4 : ℝ) ^ (2 * tx p q + 3 + 0) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    rw [← mul_assoc, hpow]
  have hc := chernoff_upper_four_mu n pr s U hU hdisj P
    (CT p q 0 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)))
    (CB (tx p q) * CB (tx p q) * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ))) hsum ha
  refine hc.trans (Real.exp_le_exp.mpr ?_)
  have hb1 : (1 : ℝ) ≤ (betaT p q 0 : ℝ) := by exact_mod_cast (betaT_bounds hp (q := q) (k := 0)).1
  have hmono : (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤ (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (div_le_div_of_nonneg_right hb1 (Nat.cast_nonneg q))
  have hCT_ge : (4 : ℝ) ≤ CT p q 0 := by
    unfold CT
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (4 : ℝ) ^ (2 * tx p q + 3 + 0) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hnr_nn : 0 ≤ (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)) := by positivity
  nlinarith

lemma prob_not_GoodTrunk_step_le {p q n : ℕ} (hp : 2 ≤ p) (hpq : p < q) (_hcop : Nat.Coprime p q)
    (hn : 1 ≤ n) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (x y : Fin n) (hxy : x ≠ y) (hx : ∀ i, r i ≠ x) (hy : ∀ i, r i ≠ y)
    (k : ℕ) (hk : k + 1 ≤ st p q) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) |
        GoodTrunk p q n r x y (edgeFinset n G) k ∧
        CT p q (k + 1) * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)) ≤
          ((trunkSet p q n r x y (edgeFinset n G) (k + 1)).card : ℝ)} ≤
      Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) := by
  let F : Finset (Sym2 (Fin n)) := {s(x, y)}
  have hFdiag : ∀ e ∈ F, ¬ e.IsDiag := by
    intro e he; rw [Finset.mem_singleton.mp he, Sym2.mk_isDiag_iff]; exact hxy
  have hFr : ∀ e ∈ F, ∀ i, r i ∉ e := by
    intro e he i; rw [Finset.mem_singleton.mp he, Sym2.mem_iff]
    rintro (h | h); exact hx i h; exact hy i h
  have heF : s(x, y) ∈ F := Finset.mem_singleton_self _
  have hxF : x ∈ endVertsF F :=
    Finset.mem_biUnion.mpr ⟨s(x, y), heF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left x y⟩⟩
  have hyF : y ∈ endVertsF F :=
    Finset.mem_biUnion.mpr ⟨s(x, y), heF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right x y⟩⟩
  have hendF : endVertsF F = {x, y} := by
    ext v; simp only [endVertsF, F, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left,
      Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff, Finset.mem_insert]
  have hsupp_eq : suppVertsF r F = baseVerts2 r x y := by
    ext v; simp only [suppVertsF, baseVerts2, F, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_singleton, exists_eq_left, Finset.mem_filter, Finset.mem_univ, true_and,
      Sym2.mem_iff, Finset.mem_insert]
  have husedB_eq : ∀ E, allUsedBF p q n r F E (tx p q + 1) = usedB2 p q n r x y E := by
    intro E; ext v
    rw [mem_allUsedBF_iff, hsupp_eq, hendF]
    simp only [usedB2, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_range]
    constructor
    · intro h
      rcases h with hbase | ⟨z, hz, m, hm, hv⟩
      · exact Or.inl hbase
      · rcases hz with rfl | rfl
        · exact Or.inr ⟨m, hm, Or.inl hv⟩
        · exact Or.inr ⟨m, hm, Or.inr hv⟩
    · intro h
      rcases h with hbase | ⟨m, hm, hv⟩
      · exact Or.inl hbase
      · rcases hv with hv | hv
        · exact Or.inr ⟨x, Or.inl rfl, m, hm, hv⟩
        · exact Or.inr ⟨y, Or.inr rfl, m, hm, hv⟩
  have husedT_eq : ∀ E, allUsedTF p q n r F E (k + 1) = usedT1 p q n r x y E k := by
    intro E; rw [allUsedTF, usedT1_eq_biUnion, husedB_eq]; congr 1
    ext v; simp only [F, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left, trunkSetSym2_mk]
  let Ucut := cutTFStep p q n r F k
  let Good : Finset (Sym2 (Fin n)) → Prop := fun Hout => GoodTrunk p q n r x y Hout k
  let Bad : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop := fun Hout Hin =>
    CT p q (k + 1) * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)) ≤
      ((trunkSet p q n r x y (Hout ∪ Hin) (k + 1)).card : ℝ)
  have hsub_top : {G : SimpleGraph (Fin n) |
      GoodTrunk p q n r x y (edgeFinset n G) k ∧
      CT p q (k + 1) * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)) ≤
        ((trunkSet p q n r x y (edgeFinset n G) (k + 1)).card : ℝ)} ⊆
      {G | Good (edgeFinset n G \ Ucut (edgeFinset n G)) ∧
        Bad (edgeFinset n G \ Ucut (edgeFinset n G)) (edgeFinset n G ∩ Ucut (edgeFinset n G))} := by
    intro G ⟨hGk, hcard⟩
    have hsplit : (edgeFinset n G \ Ucut (edgeFinset n G)) ∪ (edgeFinset n G ∩ Ucut (edgeFinset n G)) =
        edgeFinset n G := Finset.sdiff_union_inter _ _
    have hsc0 := (cutTFStep_selfConsistent r hr F hFr k (edgeFinset n G) ∅ (Finset.empty_subset _)).2.1
    refine ⟨fun m hm => ?_, by dsimp only [Bad]; rwa [hsplit]⟩
    have heq := hsc0 s(x, y) heF m hm
    simp only [Finset.union_empty, trunkSetSym2_mk] at heq
    rw [heq]; exact hGk m hm
  refine (measureReal_mono hsub_top (measure_ne_top _ _)).trans ?_
  refine binomialRandom_real_selfConsistent_cut_le n pr Ucut
    (fun E => crossCut_subset_allEdges n _ _)
    (fun E E' hE' => (cutTFStep_selfConsistent r hr F hFr k E E' hE').2.2)
    Good Bad (Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ))))) (Real.exp_nonneg _) ?_
  intro E0 _ hdisj0 hGk
  have hsc := fun E' hE' => cutTFStep_selfConsistent r hr F hFr k E0 E' hE'
  have hB_inv : ∀ E' ⊆ Ucut E0, ∀ z ∈ endVertsF F, ∀ m ≤ tx p q,
      layerBSet p q n r z (E0 ∪ E') m = layerBSet p q n r z E0 m := by
    intro E' hE' z hz m hm
    have h := (hsc E' hE').1 z hz m hm
    rwa [Finset.sdiff_eq_self_of_disjoint hdisj0] at h
  have hT_inv : ∀ E' ⊆ Ucut E0, ∀ m ≤ k,
      trunkSet p q n r x y (E0 ∪ E') m = trunkSet p q n r x y E0 m := by
    intro E' hE' m hm
    have h := (hsc E' hE').2.1 s(x, y) heF m hm
    rw [Finset.sdiff_eq_self_of_disjoint hdisj0] at h
    simpa [trunkSetSym2_mk] using h
  have hA_card : ((trunkSet p q n r x y E0 k).card : ℝ) ≤
      CT p q k * (n : ℝ) ^ ((betaT p q k : ℝ) / (q : ℝ)) := hGk k le_rfl
  set A := trunkSet p q n r x y E0 k
  set R := (slotT p q (k + 1)).image r
  set s := Finset.univ \ usedT1 p q n r x y E0 k
  let U : Fin n → Finset (Sym2 (Fin n)) := fun w => (A ∪ R).image (fun v => s(w, v))
  have hAR_sub : A ∪ R ⊆ usedT1 p q n r x y E0 k := by
    intro v hv
    rw [usedT1_eq_biUnion, Finset.mem_union]
    rcases Finset.mem_union.mp hv with hvA | hvR
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), hvA⟩)
    · rcases Finset.mem_image.mp hvR with ⟨i, _, rfl⟩
      exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i))))
  have hU_sub_cut : ∀ w ∈ s, U w ⊆ Ucut E0 := by
    intro w hw e he
    rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
    have hwv : w ≠ v := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hAR_sub hv)
    refine (mem_crossCut_iff hwv).mpr (Or.inl ⟨?_, ?_⟩)
    · rw [husedT_eq]; exact hw
    · rcases Finset.mem_union.mp hv with hvA | hvR
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
        · rw [husedT_eq]; exact hAR_sub (Finset.mem_union_left _ hvA)
        · intro hmem
          cases k with
          | zero =>
              rw [allUsedTF, husedB_eq] at hmem
              exact Finset.disjoint_left.mp (trunkSet_disjoint_usedB2 r x y E0 0) hvA hmem
          | succ k' =>
              have hprev_eq : allUsedTF p q n r F E0 (k' + 1) = usedT1 p q n r x y E0 k' := by
                rw [allUsedTF, usedT1_eq_biUnion, husedB_eq]; congr 1
                ext u; simp only [F, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left, trunkSetSym2_mk]
              rw [hprev_eq] at hmem
              dsimp only [A] at hvA
              rw [trunkSet_succ_eq] at hvA
              exact (Finset.mem_filter.mp hvA).2.1 hmem
      · exact Finset.mem_union_right _ hvR
  have hU : ∀ w ∈ s, U w ⊆ allEdges n := fun w hw => (hU_sub_cut w hw).trans (crossCut_subset_allEdges n _ _)
  have hdisj : (s : Set (Fin n)).PairwiseDisjoint U := by
    intro w1 hw1 w2 hw2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨v1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨v2, hv2, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne h1.symm
    · exact (Finset.mem_sdiff.mp hw1).2 (h2 ▸ hAR_sub hv2)
  let P : Fin n → Finset (Sym2 (Fin n)) → Prop := fun w E =>
    (∃ a ∈ A, s(w, a) ∈ E) ∧ ∀ b ∈ R, s(w, b) ∈ E
  have hsub_ev : {G : SimpleGraph (Fin n) | Bad E0 (edgeFinset n G ∩ Ucut E0)} ⊆
      {G | CT p q (k + 1) * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)) ≤
        ((s.filter (fun w => P w (edgeFinset n G ∩ U w))).card : ℝ)} := by
    intro G hcard
    dsimp only [Bad, Set.mem_ofPred_eq] at hcard
    refine hcard.trans ?_
    have hsubI : edgeFinset n G ∩ Ucut E0 ⊆ Ucut E0 := Finset.inter_subset_right
    have hused2 : usedT1 p q n r x y (E0 ∪ (edgeFinset n G ∩ Ucut E0)) k =
        usedT1 p q n r x y E0 k := by
      rw [usedT1_eq_biUnion, usedT1_eq_biUnion]
      have hB2 : usedB2 p q n r x y (E0 ∪ (edgeFinset n G ∩ Ucut E0)) =
          usedB2 p q n r x y E0 := by
        unfold usedB2; congr 1
        refine Finset.biUnion_congr rfl fun m hm => by
          have hm' := Finset.mem_range.mp hm
          rw [hB_inv _ hsubI x hxF m (by omega), hB_inv _ hsubI y hyF m (by omega)]
      rw [hB2]; congr 1
      refine Finset.biUnion_congr rfl fun m hm => hT_inv _ hsubI m (by have := Finset.mem_range.mp hm; omega)
    have hEq : trunkSet p q n r x y (E0 ∪ (edgeFinset n G ∩ Ucut E0)) (k + 1) =
        s.filter (fun w => P w (edgeFinset n G ∩ U w)) := by
      rw [trunkSet_succ_eq, hused2, hT_inv _ hsubI k le_rfl]
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, Finset.mem_sdiff, P]
      refine and_congr_right fun hw_not => ?_
      have hw : w ∈ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_not⟩
      have hedge : ∀ v ∈ A ∪ R,
          s(w, v) ∈ E0 ∪ (edgeFinset n G ∩ Ucut E0) ↔
            s(w, v) ∈ edgeFinset n G ∩ U w := by
        intro v hv
        have hmemU : s(w, v) ∈ U w := Finset.mem_image_of_mem _ hv
        have hmemCut : s(w, v) ∈ Ucut E0 := hU_sub_cut w hw hmemU
        have hnotE0 : s(w, v) ∉ E0 := Finset.disjoint_right.mp hdisj0 hmemCut
        simp only [Finset.mem_union, Finset.mem_inter, hmemCut, hmemU, hnotE0, false_or, and_true]
      constructor
      · intro ⟨⟨a, ha, hwa⟩, hslot⟩
        refine ⟨⟨a, ha, (hedge a (Finset.mem_union_left _ ha)).mp hwa⟩, fun b hb => ?_⟩
        rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
        exact (hedge (r i) (Finset.mem_union_right _ hb)).mp (hslot i hi)
      · intro ⟨⟨a, ha, hwa⟩, hR⟩
        refine ⟨⟨a, ha, (hedge a (Finset.mem_union_left _ ha)).mpr hwa⟩, fun i hi => ?_⟩
        have hri : r i ∈ R := Finset.mem_image_of_mem r hi
        exact (hedge (r i) (Finset.mem_union_right _ hri)).mpr (hR (r i) hri)
    rw [hEq]
  refine (measureReal_mono hsub_ev (measure_ne_top _ _)).trans ?_
  have hAR_disj : Disjoint A R := by
    rw [Finset.disjoint_left]; intro v hvA hvR
    rcases Finset.mem_image.mp hvR with ⟨i, _, rfl⟩
    exact Finset.disjoint_left.mp (trunkSet_disjoint_usedB2 r x y E0 k) hvA
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i))))
  have hR_card : R.card = dT p q (k + 1) := by
    rw [Finset.card_image_of_injective _ hr, card_slotT hk]
  have hsum : ∑ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real
      {G | P w (edgeFinset n G ∩ U w)} ≤ CT p q k * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)) := by
    have heach : ∀ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real
        {G | P w (edgeFinset n G ∩ U w)} ≤ (A.card : ℝ) * (pr : ℝ) ^ (dT p q (k + 1) + 1) := by
      intro w hw
      have hwA : w ∉ A := fun h => (Finset.mem_sdiff.mp hw).2 (hAR_sub (Finset.mem_union_left _ h))
      have hwR : w ∉ R := fun h => (Finset.mem_sdiff.mp hw).2 (hAR_sub (Finset.mem_union_right _ h))
      have hset_w : {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ U w)} =
          {G | (∃ a ∈ A, s(w, a) ∈ edgeFinset n G) ∧ ∀ b ∈ R, s(w, b) ∈ edgeFinset n G} := by
        ext G; simp only [Set.mem_ofPred_eq, P, Finset.mem_inter]
        refine and_congr ?_ ?_
        · exact exists_congr fun a => and_congr_right fun ha =>
            ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_left _ ha)⟩⟩
        · exact forall₂_congr fun b hb =>
            ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_right _ hb)⟩⟩
      rw [hset_w, ← hR_card]
      exact prob_exists_and_all_le pr w A R hwA hwR hAR_disj
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hs_le : (s.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ s).trans (by simp)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hq_eq : (betaT p q k : ℝ) / (q : ℝ) +
        ((q : ℝ) - ((dT p q (k + 1) + 1 : ℕ) : ℝ) * (p : ℝ)) / (q : ℝ) =
        (betaT p q (k + 1) : ℝ) / (q : ℝ) := by
      have hnat := betaT_succ_eq hp hpq (k := k)
      have hr : (betaT p q (k + 1) : ℝ) + ((dT p q (k + 1) + 1 : ℕ) : ℝ) * (p : ℝ) =
          (betaT p q k : ℝ) + (q : ℝ) := by exact_mod_cast hnat
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      field_simp; linarith
    calc (s.card : ℝ) * ((A.card : ℝ) * (pr : ℝ) ^ (dT p q (k + 1) + 1))
      _ = (A.card : ℝ) * ((s.card : ℝ) * (pr : ℝ) ^ (dT p q (k + 1) + 1)) := by ring
      _ ≤ (CT p q k * (n : ℝ) ^ ((betaT p q k : ℝ) / (q : ℝ))) *
            ((n : ℝ) * (pr : ℝ) ^ (dT p q (k + 1) + 1)) := by
          refine mul_le_mul hA_card (mul_le_mul_of_nonneg_right hs_le (pow_nonneg pr.2.1 _))
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg pr.2.1 _)) (mul_nonneg (CT_pos _ _ _).le (by positivity))
      _ = CT p q k * ((n : ℝ) ^ ((betaT p q k : ℝ) / (q : ℝ)) *
            (n : ℝ) ^ (((q : ℝ) - ((dT p q (k + 1) + 1 : ℕ) : ℝ) * (p : ℝ)) / (q : ℝ))) := by
          rw [n_mul_pr_pow (by omega) hn pr hpr]; ring
      _ = CT p q k * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)) := by
          rw [← Real.rpow_add hn_pos, hq_eq]
  have ha : 4 * (CT p q k * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ))) ≤
      CT p q (k + 1) * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)) := by
    unfold CT
    have hpow : 4 * (4 : ℝ) ^ (2 * tx p q + 3 + k) = (4 : ℝ) ^ (2 * tx p q + 3 + (k + 1)) := by
      rw [← pow_succ', Nat.add_assoc]
    rw [← mul_assoc, hpow]
  have hc := chernoff_upper_four_mu n pr s U hU hdisj P
    (CT p q (k + 1) * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)))
    (CT p q k * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ))) hsum ha
  refine hc.trans (Real.exp_le_exp.mpr ?_)
  have hb1 : (1 : ℝ) ≤ (betaT p q (k + 1) : ℝ) := by exact_mod_cast (betaT_bounds hp (q := q) (k := k + 1)).1
  have hmono : (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤ (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (div_le_div_of_nonneg_right hb1 (Nat.cast_nonneg q))
  have hCT_ge : (4 : ℝ) ≤ CT p q (k + 1) := by
    unfold CT
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (4 : ℝ) ^ (2 * tx p q + 3 + (k + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hnr_nn : 0 ≤ (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)) := by positivity
  nlinarith

lemma prob_not_GoodTrunk_le {p q n : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hn : 1 ≤ n) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (x y : Fin n) (hxy : x ≠ y) (hx : ∀ i, r i ≠ x) (hy : ∀ i, r i ≠ y) :
    ∀ k ≤ st p q,
      (SimpleGraph.binomialRandom (Fin n) pr).real
        {G : SimpleGraph (Fin n) |
          GoodBranch p q n r x (edgeFinset n G) (tx p q) ∧
          GoodBranch p q n r y (edgeFinset n G) (tx p q) ∧
          ¬ GoodTrunk p q n r x y (edgeFinset n G) k} ≤
        ((k + 1 : ℕ) : ℝ) * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ))))
  | 0, _ => by
      have hsub : {G : SimpleGraph (Fin n) |
          GoodBranch p q n r x (edgeFinset n G) (tx p q) ∧
          GoodBranch p q n r y (edgeFinset n G) (tx p q) ∧
          ¬ GoodTrunk p q n r x y (edgeFinset n G) 0} ⊆
          {G | GoodBranch p q n r x (edgeFinset n G) (tx p q) ∧
            GoodBranch p q n r y (edgeFinset n G) (tx p q) ∧
            CT p q 0 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)) ≤
              ((trunkSet p q n r x y (edgeFinset n G) 0).card : ℝ)} := by
        intro G ⟨hGx, hGy, hnot⟩
        simp only [GoodTrunk, not_forall, not_le] at hnot
        obtain ⟨m, hm, hlt⟩ := hnot
        have hm0 : m = 0 := by omega
        subst hm0; exact ⟨hGx, hGy, le_of_lt hlt⟩
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
      simpa using prob_not_GoodTrunk_zero_le hp hpq hcop hn pr hpr r hr x y hxy hx hy
  | k + 1, hk => by
      have ih := prob_not_GoodTrunk_le hp hpq hcop hn pr hpr r hr x y hxy hx hy k (by omega)
      have hstep := prob_not_GoodTrunk_step_le hp hpq hcop hn pr hpr r hr x y hxy hx hy k hk
      have hsub : {G : SimpleGraph (Fin n) |
          GoodBranch p q n r x (edgeFinset n G) (tx p q) ∧
          GoodBranch p q n r y (edgeFinset n G) (tx p q) ∧
          ¬ GoodTrunk p q n r x y (edgeFinset n G) (k + 1)} ⊆
          {G | GoodBranch p q n r x (edgeFinset n G) (tx p q) ∧
            GoodBranch p q n r y (edgeFinset n G) (tx p q) ∧
            ¬ GoodTrunk p q n r x y (edgeFinset n G) k} ∪
          {G | GoodTrunk p q n r x y (edgeFinset n G) k ∧
            CT p q (k + 1) * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)) ≤
              ((trunkSet p q n r x y (edgeFinset n G) (k + 1)).card : ℝ)} := by
        intro G ⟨hGx, hGy, hnot⟩
        by_cases hGk : GoodTrunk p q n r x y (edgeFinset n G) k
        · refine Or.inr ⟨hGk, ?_⟩
          simp only [GoodTrunk, not_forall, not_le] at hnot
          obtain ⟨m, hm, hlt⟩ := hnot
          have hmeq : m = k + 1 := by
            by_contra hne
            exact absurd (hGk m (by omega)) (not_le_of_gt hlt)
          subst hmeq; exact le_of_lt hlt
        · exact Or.inl ⟨hGx, hGy, hGk⟩
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans ?_)
      have hadd := add_le_add ih hstep
      have hcast : ((k + 1 : ℕ) : ℝ) * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) +
          Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) =
          ((k + 1 + 1 : ℕ) : ℝ) * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) := by
        push_cast; ring
      linarith [hadd, hcast]

theorem prob_not_GoodAllLayers_le {p q n : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hn : 1 ≤ n) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) | ¬ GoodAllLayers p q n (edgeFinset n G)} ≤
      (n : ℝ) ^ (krH2 p q + 2) * ((tx p q + st p q + 2 : ℕ) : ℝ) *
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) := by
  let BadB : (Fin (krH2 p q) → Fin n) × Fin n → Set (SimpleGraph (Fin n)) := fun rz =>
    {G | Function.Injective rz.1 ∧ (∀ i, rz.1 i ≠ rz.2) ∧
      ¬ GoodBranch p q n rz.1 rz.2 (edgeFinset n G) (tx p q)}
  let BadT : (Fin (krH2 p q) → Fin n) × Fin n × Fin n → Set (SimpleGraph (Fin n)) := fun rxy =>
    {G | Function.Injective rxy.1 ∧ rxy.2.1 ≠ rxy.2.2 ∧
      (∀ i, rxy.1 i ≠ rxy.2.1) ∧ (∀ i, rxy.1 i ≠ rxy.2.2) ∧
      GoodBranch p q n rxy.1 rxy.2.1 (edgeFinset n G) (tx p q) ∧
      GoodBranch p q n rxy.1 rxy.2.2 (edgeFinset n G) (tx p q) ∧
      ¬ GoodTrunk p q n rxy.1 rxy.2.1 rxy.2.2 (edgeFinset n G) (st p q)}
  have hsub : {G : SimpleGraph (Fin n) | ¬ GoodAllLayers p q n (edgeFinset n G)} ⊆
      (⋃ rz ∈ (Finset.univ : Finset ((Fin (krH2 p q) → Fin n) × Fin n)), BadB rz) ∪
      (⋃ rxy ∈ (Finset.univ : Finset ((Fin (krH2 p q) → Fin n) × Fin n × Fin n)), BadT rxy) := by
    intro G hG
    simp only [Set.mem_ofPred_eq, GoodAllLayers, not_and_or] at hG
    by_cases hB : ∀ (r : Fin (krH2 p q) → Fin n), Function.Injective r → ∀ z : Fin n, (∀ i, r i ≠ z) →
        GoodBranch p q n r z (edgeFinset n G) (tx p q)
    · rcases hG with h | hT
      · exact absurd hB h
      · simp only [not_forall] at hT
        obtain ⟨r, hr, x, y, hxy, hx, hy, hnot⟩ := hT
        exact Or.inr (Set.mem_biUnion (Finset.mem_univ (r, x, y))
          ⟨hr, hxy, hx, hy, hB r hr x hx, hB r hr y hy, hnot⟩)
    · simp only [not_forall] at hB
      obtain ⟨r, hr, z, hz, hnot⟩ := hB
      exact Or.inl (Set.mem_biUnion (Finset.mem_univ (r, z)) ⟨hr, hz, hnot⟩)
  have hB_bound : (SimpleGraph.binomialRandom (Fin n) pr).real
      (⋃ rz ∈ (Finset.univ : Finset ((Fin (krH2 p q) → Fin n) × Fin n)), BadB rz) ≤
      (n : ℝ) ^ (krH2 p q + 1) * ((tx p q + 1 : ℕ) : ℝ) *
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) := by
    refine (measureReal_biUnion_finset_le Finset.univ BadB).trans ?_
    calc ∑ rz ∈ (Finset.univ : Finset ((Fin (krH2 p q) → Fin n) × Fin n)),
          (SimpleGraph.binomialRandom (Fin n) pr).real (BadB rz)
      _ ≤ ∑ _rz ∈ (Finset.univ : Finset ((Fin (krH2 p q) → Fin n) × Fin n)),
            ((tx p q + 1 : ℕ) : ℝ) * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) := by
          refine Finset.sum_le_sum fun ⟨r, z⟩ _ => ?_
          by_cases hok : Function.Injective r ∧ ∀ i, r i ≠ z
          · have hs : BadB (r, z) ⊆ {G | ¬ GoodBranch p q n r z (edgeFinset n G) (tx p q)} :=
              fun _ h => h.2.2
            exact (measureReal_mono hs (measure_ne_top _ _)).trans
              (prob_not_GoodBranch_le hp hpq hcop hn pr hpr r hok.1 z hok.2 (tx p q) le_rfl)
          · have hemp : BadB (r, z) = ∅ := by
              ext G; simp only [BadB, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              intro h; exact hok ⟨h.1, h.2.1⟩
            rw [hemp, measureReal_empty]; positivity
      _ = (n : ℝ) ^ (krH2 p q + 1) * ((tx p q + 1 : ℕ) : ℝ) *
            Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
            Nat.cast_pow, pow_succ]
          ring
  have hT_bound : (SimpleGraph.binomialRandom (Fin n) pr).real
      (⋃ rxy ∈ (Finset.univ : Finset ((Fin (krH2 p q) → Fin n) × Fin n × Fin n)), BadT rxy) ≤
      (n : ℝ) ^ (krH2 p q + 2) * ((st p q + 1 : ℕ) : ℝ) *
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) := by
    refine (measureReal_biUnion_finset_le Finset.univ BadT).trans ?_
    calc ∑ rxy ∈ (Finset.univ : Finset ((Fin (krH2 p q) → Fin n) × Fin n × Fin n)),
          (SimpleGraph.binomialRandom (Fin n) pr).real (BadT rxy)
      _ ≤ ∑ _rxy ∈ (Finset.univ : Finset ((Fin (krH2 p q) → Fin n) × Fin n × Fin n)),
            ((st p q + 1 : ℕ) : ℝ) * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) := by
          refine Finset.sum_le_sum fun ⟨r, x, y⟩ _ => ?_
          by_cases hok : Function.Injective r ∧ x ≠ y ∧ (∀ i, r i ≠ x) ∧ (∀ i, r i ≠ y)
          · have hs : BadT (r, x, y) ⊆
                {G | GoodBranch p q n r x (edgeFinset n G) (tx p q) ∧
                  GoodBranch p q n r y (edgeFinset n G) (tx p q) ∧
                  ¬ GoodTrunk p q n r x y (edgeFinset n G) (st p q)} :=
              fun _ h => h.2.2.2.2
            exact (measureReal_mono hs (measure_ne_top _ _)).trans
              (prob_not_GoodTrunk_le hp hpq hcop hn pr hpr r hok.1 x y hok.2.1 hok.2.2.1 hok.2.2.2
                (st p q) le_rfl)
          · have hemp : BadT (r, x, y) = ∅ := by
              ext G; simp only [BadT, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              intro h; exact hok ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
            rw [hemp, measureReal_empty]; positivity
      _ = (n : ℝ) ^ (krH2 p q + 2) * ((st p q + 1 : ℕ) : ℝ) *
            Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
            Nat.cast_pow, pow_succ]
          ring
  have hmain := (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hB_bound hT_bound))
  have hpow_le : (n : ℝ) ^ (krH2 p q + 1) ≤ (n : ℝ) ^ (krH2 p q + 2) :=
    pow_le_pow_right₀ (by exact_mod_cast hn) (by omega)
  have h1 : (n : ℝ) ^ (krH2 p q + 1) * ((tx p q + 1 : ℕ) : ℝ) *
      Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) ≤
      (n : ℝ) ^ (krH2 p q + 2) * ((tx p q + 1 : ℕ) : ℝ) *
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le (by positivity)) (by positivity)
  have h2 : (n : ℝ) ^ (krH2 p q + 2) * ((tx p q + 1 : ℕ) : ℝ) *
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) +
      (n : ℝ) ^ (krH2 p q + 2) * ((st p q + 1 : ℕ) : ℝ) *
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) =
      (n : ℝ) ^ (krH2 p q + 2) * ((tx p q + st p q + 2 : ℕ) : ℝ) *
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) := by
    push_cast; ring
  linarith [hmain, h1, h2]

end ShelahSpencerZeroOneLaw.H2UnivGlobal
