module

public import Mathlib
public import Solution.ProbBounds
public import Solution.LogicTower
public import Solution.H1
public import Solution.H2UnivSpec
public import Solution.H2UnivGlobal
public import Solution.H2UnivPriv

/-!
# Pair-Universality Bound for `H2` (`2 ≤ p < q`, `Nat.Coprime p q`)

Combines the four global bounds (`H2UnivGlobal`), the per-family private witness lower bound
(`H2UnivPriv.prob_not_GoodPrivT_le`), and the final `IsoV` exposure cut (`cutIsoV`) to prove
`theorem prob_univ_fail_h2_le`: the failure probability of
`LogicTower.UnivPairs (evalRel (relPredH2 p q) G) M` is bounded by an explicit stretched
exponential sum.
-/

@[expose] public section

open Filter MeasureTheory Finset unitInterval
open scoped Classical

namespace ShelahSpencerZeroOneLaw.H2Univ

open ShelahSpencerZeroOneLaw.H1
open ShelahSpencerZeroOneLaw.LogicTower
open ShelahSpencerZeroOneLaw.H2UnivSpec
open ShelahSpencerZeroOneLaw.H2UnivGlobal
open ShelahSpencerZeroOneLaw.H2UnivPriv

/-! ## Part 1: Elementary Inequalities & `isoVH2` Lower Bound -/

/-- For `0 ≤ x ≤ 1/2`, `exp (-2 * x) ≤ 1 - x`. -/
lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    linarith [Real.add_one_le_exp (2 * x)]
  have h3 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h4 : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    h3.trans (mul_le_mul_of_nonneg_left h2 h1.le)
  rw [show (-2 * x : ℝ) = -(2 * x) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos (2 * x))).mpr (by linarith)

/-- Lower-bound constant for a single `v ∈ isoVH2` realizing a subset `S ⊆ F` (`|F| ≤ M`). -/
noncomputable def qHitH2 (p q M : ℕ) : ℝ :=
  ((1 : ℝ) / 4 * cT p q (st p q)) ^ M * Real.exp (-2 * (M : ℝ) * CT p q (st p q))

lemma qHitH2_pos (p q M : ℕ) : 0 < qHitH2 p q M := by
  unfold qHitH2
  have := cT_pos p q (st p q)
  positivity

lemma qHitH2_le_one (p q M : ℕ) : qHitH2 p q M ≤ 1 := by
  unfold qHitH2
  have h1 : ((1 : ℝ) / 4 * cT p q (st p q)) ^ M ≤ 1 := by
    refine pow_le_one₀ (by have := cT_pos p q (st p q); positivity) ?_
    have := cT_le_half p q (st p q); linarith
  have h2 : Real.exp (-2 * (M : ℝ) * CT p q (st p q)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := CT_pos p q (st p q)
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  nlinarith [Real.exp_pos (-2 * (M : ℝ) * CT p q (st p q))]

/-- Exact cardinality of `VsetH2 p q n` equals `mVH2 p q n` whenever `1 ≤ n` and `p < q`. -/
lemma card_VsetH2_eq {p q n : ℕ} (hpq : p < q) (hn : 1 ≤ n) :
    (VsetH2 p q n).card = mVH2 p q n := by
  have hm_le : mVH2 p q n ≤ n := by
    unfold mVH2
    refine Nat.floor_le_of_le ?_
    have hnpq : (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (n : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
        ((div_le_one (by exact_mod_cast (by omega : 0 < q))).mpr (by exact_mod_cast (by omega : p ≤ q)))
    linarith [Real.rpow_nonneg (Nat.cast_nonneg n) ((p : ℝ) / (q : ℝ))]
  have hbij : (VsetH2 p q n).card = (Finset.range (mVH2 p q n)).card := by
    refine Finset.card_bij (fun (v : Fin n) _ => v.val) ?_ ?_ ?_
    · intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
    · intro u _ v _ h; exact Fin.ext h
    · intro k hk
      have hkn : k < n := lt_of_lt_of_le (Finset.mem_range.mp hk) hm_le
      exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
  simpa using hbij

/-- Deterministic lower bound `|isoVH2 r F E| ≥ (1 / 40) * n^{p/q}` under
`GoodIsoV ∧ GoodDegV` and `|allUsedTF (st)| ≤ Cused * n^{(p-1)/q}`. -/
lemma card_isoVH2_ge {p q n M : ℕ} (_hp : 2 ≤ p) (hpq : p < q) (hn : 1 ≤ n)
    (hnpq : (32 : ℝ) ≤ (n : ℝ) ^ ((p : ℝ) / (q : ℝ)))
    (hbigV : 80 * Cused p q M ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))))
    (r : Fin (krH2 p q) → Fin n) (F : Finset (Sym2 (Fin n))) (E : Finset (Sym2 (Fin n)))
    (hE : E ⊆ allEdges n)
    (hIso : GoodIsoV p q n E) (hDegV : GoodDegV p q n E)
    (hS : ((allUsedTF p q n r F E (st p q)).card : ℝ) ≤
      Cused p q M * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ))) :
    (1 : ℝ) / 40 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ ((isoVH2 p q n r F E).card : ℝ) := by
  set S := allUsedTF p q n r F E (st p q)
  set V := VsetH2 p q n
  set EV := (allEdges n).filter fun e => e ∈ E ∧ ∀ v ∈ e, v ∈ V
  set BadInV := EV.biUnion fun e => V.filter fun v => v ∈ e
  set BadS := S.biUnion fun u => V.filter fun v => s(u, v) ∈ E
  have hsub : V \ isoVH2 p q n r F E ⊆ (V ∩ S) ∪ BadInV ∪ BadS := by
    intro v hv
    obtain ⟨hvV, hvNot⟩ := Finset.mem_sdiff.mp hv
    simp only [isoVH2, Finset.mem_filter, Finset.mem_sdiff] at hvNot
    by_cases hvS : v ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvV, hvS⟩))
    · push Not at hvNot
      obtain ⟨u, huVS, hvu⟩ := hvNot ⟨hvV, hvS⟩
      rcases Finset.mem_union.mp huVS with huV | huS
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_biUnion.mpr ⟨s(v, u), ?_, Finset.mem_filter.mpr ⟨hvV, Sym2.mem_mk_left v u⟩⟩
        refine Finset.mem_filter.mpr ⟨hE hvu, hvu, fun w hw => ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      · refine Finset.mem_union_right _ ?_
        refine Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_filter.mpr ⟨hvV, by rwa [Sym2.eq_swap]⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hVS_card : ((V ∩ S).card : ℝ) ≤ (1 : ℝ) / 80 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
    have h1 : ((V ∩ S).card : ℝ) ≤ (S.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
    have hpow : (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) =
        (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hhalf_le : (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      rw [div_le_div_iff₀ (by positivity) hq_pos]; linarith
    have hC_le : Cused p q M ≤ (1 : ℝ) / 80 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by linarith
    calc ((V ∩ S).card : ℝ)
      _ ≤ Cused p q M * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := h1.trans hS
      _ ≤ ((1 : ℝ) / 80 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hn_pos.le _)
      _ = (1 : ℝ) / 80 * ((n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by ring
      _ = (1 : ℝ) / 80 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by rw [hpow]
  have hBadInV_card : (BadInV.card : ℝ) ≤ (3 : ℝ) / 4 * (mVH2 p q n : ℝ) := by
    have h1 : BadInV.card ≤ ∑ e ∈ EV, (V.filter fun v => v ∈ e).card := Finset.card_biUnion_le
    have h2 : ∑ e ∈ EV, (V.filter fun v => v ∈ e).card ≤ ∑ _e ∈ EV, 2 := by
      refine Finset.sum_le_sum fun e _ => ?_
      induction e using Sym2.ind with
      | _ a b =>
        have hsub2 : V.filter (fun v => v ∈ s(a, b)) ⊆ {a, b} := by
          intro v hv
          rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hv).2 with h | h
          · rw [h]; exact Finset.mem_insert_self a {b}
          · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        exact (Finset.card_le_card hsub2).trans (Finset.card_le_two)
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h3 : (BadInV.card : ℝ) ≤ 2 * (EV.card : ℝ) := by
      have : BadInV.card ≤ 2 * EV.card := by omega
      exact_mod_cast this
    have hEV : (EV.card : ℝ) ≤ (3 : ℝ) / 8 * (mVH2 p q n : ℝ) := hIso
    linarith
  have hBadS_card : (BadS.card : ℝ) ≤ (1 : ℝ) / 80 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
    have h1 : (BadS.card : ℝ) ≤ ∑ u ∈ S, ((V.filter fun v => s(u, v) ∈ E).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ u ∈ S, ((V.filter fun v => s(u, v) ∈ E).card : ℝ) ≤
        (S.card : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) := by
      calc ∑ u ∈ S, ((V.filter fun v => s(u, v) ∈ E).card : ℝ)
        _ ≤ ∑ _u ∈ S, (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) := Finset.sum_le_sum fun u _ => hDegV u
        _ = (S.card : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hpow : (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) *
        ((n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) * (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ)))) =
        (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      field_simp; ring
    calc (BadS.card : ℝ)
      _ ≤ (S.card : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) := h1.trans h2
      _ ≤ (Cused p q M * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ))) * (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_right hS (Real.rpow_nonneg hn_pos.le _)
      _ ≤ ((1 : ℝ) / 80 * (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ))) *
            (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_pos.le _))
            (Real.rpow_nonneg hn_pos.le _)
      _ = (1 : ℝ) / 80 * ((n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) *
            ((n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) * (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))))) := by ring
      _ = (1 : ℝ) / 80 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by rw [hpow]
  have hsdiff_card : ((V \ isoVH2 p q n r F E).card : ℝ) ≤
      ((V ∩ S).card : ℝ) + (BadInV.card : ℝ) + (BadS.card : ℝ) := by
    have h1 : (V \ isoVH2 p q n r F E).card ≤ ((V ∩ S) ∪ BadInV ∪ BadS).card := Finset.card_le_card hsub
    have h2 : ((V ∩ S) ∪ BadInV ∪ BadS).card ≤ (V ∩ S).card + BadInV.card + BadS.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    exact_mod_cast h1.trans h2
  have hiso_sub : isoVH2 p q n r F E ⊆ V :=
    (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hV_split : (V.card : ℝ) = ((isoVH2 p q n r F E).card : ℝ) + ((V \ isoVH2 p q n r F E).card : ℝ) := by
    have := Finset.card_sdiff_add_card_eq_card hiso_sub
    have : V.card = (isoVH2 p q n r F E).card + (V \ isoVH2 p q n r F E).card := by omega
    exact_mod_cast this
  have hV_eq : (V.card : ℝ) = (mVH2 p q n : ℝ) := by exact_mod_cast card_VsetH2_eq hpq hn
  have hmV_ge : (7 : ℝ) / 32 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (mVH2 p q n : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((1 : ℝ) / 4 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)))
    change (1 : ℝ) / 4 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) < (mVH2 p q n : ℝ) + 1 at hfl
    linarith
  linarith

/-! ## Part 2: Exact Single-Vertex Realization Probability -/

/-- Monotonicity of finite products of nonnegative reals. -/
private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a t)
    have hale := hfg a (Finset.mem_insert_self a t)
    exact mul_le_mul hale
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (ha0.trans hale)

/-- Exact probability that vertex `v` has at least one neighbor in each `A e` (`e ∈ S`)
and no neighbor in `B`, when `{A e}_{e ∈ S}` and `B` are pairwise disjoint and do not contain `v`. -/
lemma prob_vertex_realizes_exact {n : ℕ} (pr : I) (v : Fin n)
    (S : Finset (Sym2 (Fin n))) (A : Sym2 (Fin n) → Finset (Fin n)) (B : Finset (Fin n))
    (hvA : ∀ e ∈ S, v ∉ A e) (hdisjA : (S : Set (Sym2 (Fin n))).PairwiseDisjoint A)
    (hvB : v ∉ B) (hAB : ∀ e ∈ S, Disjoint (A e) B) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) |
        (∀ e ∈ S, ∃ w ∈ A e, s(v, w) ∈ edgeFinset n G) ∧
        (∀ w ∈ B, s(v, w) ∉ edgeFinset n G)} =
      (∏ e ∈ S, (1 - (1 - (pr : ℝ)) ^ (A e).card)) * (1 - (pr : ℝ)) ^ B.card := by
  let UA : Sym2 (Fin n) → Finset (Sym2 (Fin n)) := fun e => (A e).image (fun w => s(v, w))
  let Uall : Finset (Sym2 (Fin n)) := S.biUnion UA
  let UB : Finset (Sym2 (Fin n)) := B.image (fun w => s(v, w))
  have hUA : ∀ e ∈ S, UA e ⊆ allEdges n := fun e he => starEdges_subset_allEdges v (A e) (hvA e he)
  have hUall : Uall ⊆ allEdges n := Finset.biUnion_subset.mpr hUA
  have hUB : UB ⊆ allEdges n := starEdges_subset_allEdges v B hvB
  have hdisj_star : ∀ {X Y : Finset (Fin n)}, v ∉ X → v ∉ Y → Disjoint X Y →
      Disjoint (X.image fun w => s(v, w)) (Y.image fun w => s(v, w)) := by
    intro X Y hvX hvY hXY
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨y, hy, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨_, h2⟩
    · exact Finset.disjoint_left.mp hXY hx hy
    · exact hvY (h2 ▸ hy)
  have hdisjUA : (S : Set (Sym2 (Fin n))).PairwiseDisjoint UA := by
    intro e1 he1 e2 he2 hne
    exact hdisj_star (hvA e1 he1) (hvA e2 he2) (hdisjA he1 he2 hne)
  have hdisj_allB : Disjoint Uall UB := by
    rw [Finset.disjoint_biUnion_left]
    intro e he
    exact hdisj_star (hvA e he) hvB (hAB e he)
  have hset : {G : SimpleGraph (Fin n) |
      (∀ e ∈ S, ∃ w ∈ A e, s(v, w) ∈ edgeFinset n G) ∧
      (∀ w ∈ B, s(v, w) ∉ edgeFinset n G)} =
      {G | (∀ e ∈ S, ((edgeFinset n G ∩ Uall) ∩ UA e).Nonempty) ∧
        Disjoint (edgeFinset n G ∩ UB) UB} := by
    ext G; simp only [Set.mem_ofPred_eq, Finset.Nonempty, Finset.mem_inter,
      Finset.disjoint_left, Uall, UA, UB, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hS, hB⟩
      refine ⟨fun e he => ?_, fun e ⟨heG, ⟨w, hwB, heq⟩⟩ _ => hB w hwB (heq ▸ heG)⟩
      obtain ⟨w, hwA, hvw⟩ := hS e he
      exact ⟨s(v, w), ⟨hvw, ⟨e, he, w, hwA, rfl⟩⟩, w, hwA, rfl⟩
    · rintro ⟨hS, hB⟩
      refine ⟨fun e he => ?_, fun w hwB hvw => hB ⟨hvw, w, hwB, rfl⟩ ⟨w, hwB, rfl⟩⟩
      obtain ⟨e0, ⟨he0G, _⟩, w, hwA, rfl⟩ := hS e he
      exact ⟨w, hwA, he0G⟩
  rw [hset]
  have hind := binomialRandom_real_indep_two n pr Uall UB hUall hUB hdisj_allB
    (fun E => ∀ e ∈ S, (E ∩ UA e).Nonempty) (fun E => Disjoint E UB)
  rw [hind]
  have h1 : (SimpleGraph.binomialRandom (Fin n) pr).real
      {G | ∀ e ∈ S, ((edgeFinset n G ∩ Uall) ∩ UA e).Nonempty} =
      ∏ e ∈ S, (1 - (1 - (pr : ℝ)) ^ (A e).card) := by
    have h1a : {G : SimpleGraph (Fin n) | ∀ e ∈ S, ((edgeFinset n G ∩ Uall) ∩ UA e).Nonempty} =
        {G | ∀ e ∈ S, (edgeFinset n G ∩ UA e).Nonempty} := by
      ext G; simp only [Set.mem_ofPred_eq]
      refine forall₂_congr fun e he => ?_
      have hsube : UA e ⊆ Uall := Finset.subset_biUnion_of_mem UA he
      have hinter : (edgeFinset n G ∩ Uall) ∩ UA e = edgeFinset n G ∩ UA e := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsube]
      rw [hinter]
    rw [h1a, binomialRandom_real_indep_finset n pr S UA hUA hdisjUA (fun _ E => E.Nonempty)]
    refine Finset.prod_congr rfl fun e he => ?_
    have hcomp : {G : SimpleGraph (Fin n) | (edgeFinset n G ∩ UA e).Nonempty} =
        ({G : SimpleGraph (Fin n) | Disjoint (edgeFinset n G) (UA e)})ᶜ := by
      ext G; simp [Finset.disjoint_iff_inter_eq_empty, Finset.nonempty_iff_ne_empty]
    have h1_univ : (SimpleGraph.binomialRandom (Fin n) pr).real Set.univ = 1 := by
      simp [MeasureTheory.measureReal_def]
    rw [hcomp, MeasureTheory.measureReal_compl (Prob.measurableSet_of_fin n _), h1_univ,
      binomialRandom_real_no_edges n pr (UA e) (hUA e he), card_starEdges v (A e)]
  have h2 : (SimpleGraph.binomialRandom (Fin n) pr).real
      {G | Disjoint (edgeFinset n G ∩ UB) UB} = (1 - (pr : ℝ)) ^ B.card := by
    have h2a : {G : SimpleGraph (Fin n) | Disjoint (edgeFinset n G ∩ UB) UB} =
        {G | Disjoint (edgeFinset n G) UB} := by
      ext G; simp only [Set.mem_ofPred_eq, Finset.disjoint_left, Finset.mem_inter]
      exact ⟨fun h x hx1 hx2 => h ⟨hx1, hx2⟩ hx2, fun h x ⟨hx1, _⟩ hx2 => h hx1 hx2⟩
    rw [h2a, binomialRandom_real_no_edges n pr UB hUB, card_starEdges v B]
  rw [h1, h2]

/-! ## Part 3: Conditional `IsoV` Stage via `cutIsoV` -/

/-- For a fixed `(r, F, S)` (`S ⊆ F`, `|F| ≤ M`), under `GoodIsoV ∧ GoodDegV ∧ GoodAllLayers ∧ GoodPrivT (st)`,
the event that no `v ∈ isoVH2` realizes `S` has probability at most
`exp (-(1 / 40) * qHitH2 p q M * n^{p/q})`. -/
lemma prob_cond_isoV_fail_le {p q n M : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hn : 1 ≤ n) (_hM : 1 ≤ M) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    (hnpq : (32 : ℝ) ≤ (n : ℝ) ^ ((p : ℝ) / (q : ℝ)))
    (hbigV : 80 * Cused p q M ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))))
    (hcT_big : 2 ≤ cT p q (st p q) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)))
    (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (F S : Finset (Sym2 (Fin n))) (hFM : F.card ≤ M) (hSF : S ⊆ F)
    (hFdiag : ∀ e ∈ F, ¬ e.IsDiag) (hFr : ∀ e ∈ F, ∀ i, r i ∉ e) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) |
        GoodIsoV p q n (edgeFinset n G) ∧ GoodDegV p q n (edgeFinset n G) ∧
        GoodAllLayers p q n (edgeFinset n G) ∧ GoodPrivT p q n r F (edgeFinset n G) (st p q) ∧
        ¬ ∃ v ∈ isoVH2 p q n r F (edgeFinset n G),
          ∀ e ∈ F, ((∃ w ∈ trunkSetSym2 p q n r e (edgeFinset n G) (st p q),
            s(v, w) ∈ edgeFinset n G) ↔ e ∈ S)} ≤
      Real.exp (-(1 : ℝ) / 40 * qHitH2 p q M * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) := by
  let Ucut : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) := cutIsoV p q n r F
  let Good : Finset (Sym2 (Fin n)) → Prop := fun Hout =>
    GoodIsoV p q n Hout ∧ GoodDegV p q n Hout ∧
    ((allUsedTF p q n r F Hout (st p q)).card : ℝ) ≤
      Cused p q M * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) ∧
    (∀ e ∈ F, ((trunkSetSym2 p q n r e Hout (st p q)).card : ℝ) ≤
      CT p q (st p q) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) ∧
    GoodPrivT p q n r F Hout (st p q)
  let Bad : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop := fun Hout Hin =>
    ¬ ∃ v ∈ isoVH2 p q n r F Hout,
      ∀ e ∈ F, ((∃ w ∈ trunkSetSym2 p q n r e (Hout ∪ Hin) (st p q),
        s(v, w) ∈ Hout ∪ Hin) ↔ e ∈ S)
  have hsub_top : {G : SimpleGraph (Fin n) |
      GoodIsoV p q n (edgeFinset n G) ∧ GoodDegV p q n (edgeFinset n G) ∧
      GoodAllLayers p q n (edgeFinset n G) ∧ GoodPrivT p q n r F (edgeFinset n G) (st p q) ∧
      ¬ ∃ v ∈ isoVH2 p q n r F (edgeFinset n G),
        ∀ e ∈ F, ((∃ w ∈ trunkSetSym2 p q n r e (edgeFinset n G) (st p q),
          s(v, w) ∈ edgeFinset n G) ↔ e ∈ S)} ⊆
      {G | Good (edgeFinset n G \ Ucut (edgeFinset n G)) ∧
        Bad (edgeFinset n G \ Ucut (edgeFinset n G)) (edgeFinset n G ∩ Ucut (edgeFinset n G))} := by
    intro G ⟨hIso, hDegV, hAll, hPT, hno⟩
    have hsplit : (edgeFinset n G \ Ucut (edgeFinset n G)) ∪ (edgeFinset n G ∩ Ucut (edgeFinset n G)) =
        edgeFinset n G := Finset.sdiff_union_inter _ _
    have hsc0 := cutIsoV_selfConsistent r F (edgeFinset n G) ∅ (Finset.empty_subset _)
    simp only [Finset.union_empty] at hsc0
    have hlayer0 := hsc0.1
    have htrunk0 := hsc0.2.1
    have hiso0 := hsc0.2.2.1
    have hallT0 : ∀ m ≤ st p q,
        allUsedTF p q n r F (edgeFinset n G \ Ucut (edgeFinset n G)) m =
        allUsedTF p q n r F (edgeFinset n G) m := by
      intro m hm
      have hallB0 : allUsedBF p q n r F (edgeFinset n G \ Ucut (edgeFinset n G)) (tx p q + 1) =
          allUsedBF p q n r F (edgeFinset n G) (tx p q + 1) := by
        simp only [allUsedBF]; congr 1
        refine Finset.biUnion_congr rfl fun z' hz' => Finset.biUnion_congr rfl fun l hl => ?_
        exact hlayer0 z' hz' l (by have := Finset.mem_range.mp hl; omega)
      cases m with
      | zero => exact hallB0
      | succ m' =>
          simp only [allUsedTF]; rw [hallB0]; congr 1
          refine Finset.biUnion_congr rfl fun e' he' => Finset.biUnion_congr rfl fun l hl => ?_
          exact htrunk0 e' he' l (by have := Finset.mem_range.mp hl; omega)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · -- `GoodIsoV (E \ Ucut)`
      have hsub_e : ((allEdges n).filter fun e => e ∈ edgeFinset n G \ Ucut (edgeFinset n G) ∧
          ∀ v ∈ e, v ∈ VsetH2 p q n) ⊆
          ((allEdges n).filter fun e => e ∈ edgeFinset n G ∧ ∀ v ∈ e, v ∈ VsetH2 p q n) := by
        intro e he
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨h1, (Finset.mem_sdiff.mp h2).1, h3⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub_e)).trans hIso
    · -- `GoodDegV (E \ Ucut)`
      intro z
      have hsub_v : ((VsetH2 p q n).filter fun v => s(z, v) ∈ edgeFinset n G \ Ucut (edgeFinset n G)) ⊆
          ((VsetH2 p q n).filter fun v => s(z, v) ∈ edgeFinset n G) := by
        intro v hv
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨h1, (Finset.mem_sdiff.mp h2).1⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub_v)).trans (hDegV z)
    · -- `|allUsedTF (E \ Ucut) (st)| ≤ Cused * n^{(p-1)/q}`
      rw [hallT0 (st p q) le_rfl]
      exact card_allUsedTF_le hp hpq hcop hn r hr F hFM hFdiag hFr (edgeFinset n G) hAll (st p q) le_rfl
    · -- `∀ e ∈ F, |trunkSetSym2 e (E \ Ucut) (st)| ≤ CT(st) * n^{p/q}`
      intro e he
      rw [htrunk0 e he (st p q) le_rfl]
      induction e using Sym2.ind with
      | _ x y =>
        simp only [trunkSetSym2_mk]
        have hxy : x ≠ y := fun h => hFdiag s(x, y) he (Sym2.mk_isDiag_iff.mpr h)
        have hxr : ∀ i, r i ≠ x := fun i h => hFr s(x, y) he i (h ▸ Sym2.mem_mk_left x y)
        have hyr : ∀ i, r i ≠ y := fun i h => hFr s(x, y) he i (h ▸ Sym2.mem_mk_right x y)
        have h := hAll.2 r hr x y hxy hxr hyr (st p q) le_rfl
        rwa [betaT_st hp hpq hcop] at h
    · -- `GoodPrivT (E \ Ucut)`
      intro e he m hm
      have hpriv_eq : privT p q n r F (edgeFinset n G \ Ucut (edgeFinset n G)) e m =
          privT p q n r F (edgeFinset n G) e m := by
        unfold privT
        rw [htrunk0 e he m hm, hallT0 m (by omega)]
        refine Finset.filter_congr fun w _ => forall₂_congr fun e2 he2 => imp_congr_right fun _ => ?_
        rw [htrunk0 e2 he2 m hm]
      rw [hpriv_eq]; exact hPT e he m hm
    · -- `Bad`
      dsimp only [Bad]
      rw [hiso0, hsplit]
      exact hno
  refine (measureReal_mono hsub_top (measure_ne_top _ _)).trans ?_
  refine binomialRandom_real_selfConsistent_cut_le n pr Ucut
    (fun E => crossCut_subset_allEdges n _ _)
    (fun E E' hE' => (cutIsoV_selfConsistent r F E E' hE').2.2.2)
    Good Bad (Real.exp (-(1 : ℝ) / 40 * qHitH2 p q M * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))))
    (Real.exp_nonneg _) ?_
  intro E0 hE0_sub hdisj0 ⟨hIso0, hDegV0, hS_card0, hT_card0, hPT0⟩
  have hsc := fun E' hE' => cutIsoV_selfConsistent r F E0 E' hE'
  have htrunk_inv : ∀ E' ⊆ Ucut E0, ∀ e ∈ F,
      trunkSetSym2 p q n r e (E0 ∪ E') (st p q) = trunkSetSym2 p q n r e E0 (st p q) := by
    intro E' hE' e he
    have h := (hsc E' hE').2.1 e he (st p q) le_rfl
    rwa [Finset.sdiff_eq_self_of_disjoint hdisj0] at h
  -- Choose `A' e ⊆ privT e E0 (st) \ VsetH2` of exact size `mA := ⌊cT(st) * n^{p/q}⌋` for each `e ∈ S`
  set mA : ℕ := Nat.floor (cT p q (st p q) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)))
  have hA_ex : ∀ e ∈ S, ∃ A' : Finset (Fin n),
      A' ⊆ privT p q n r F E0 e (st p q) \ VsetH2 p q n ∧ A'.card = mA := by
    intro e he
    have hge := hPT0 e (hSF he) (st p q) le_rfl
    simp only [↓reduceIte, betaT_st hp hpq hcop] at hge
    have hmA_le : mA ≤ (privT p q n r F E0 e (st p q) \ VsetH2 p q n).card := by
      exact_mod_cast (Nat.floor_le (by have := cT_pos p q (st p q); positivity)).trans hge
    exact Finset.exists_subset_card_eq hmA_le
  let A' : Sym2 (Fin n) → Finset (Fin n) := fun e =>
    if he : e ∈ S then (hA_ex e he).choose else ∅
  have hA'_sub : ∀ e ∈ S, A' e ⊆ privT p q n r F E0 e (st p q) \ VsetH2 p q n := fun e he => by
    simp only [A', he, ↓reduceDIte]; exact (hA_ex e he).choose_spec.1
  have hA'_card : ∀ e ∈ S, (A' e).card = mA := fun e he => by
    simp only [A', he, ↓reduceDIte]; exact (hA_ex e he).choose_spec.2
  set Used := allUsedTF p q n r F E0 (st p q)
  set Wout := Finset.univ \ (VsetH2 p q n ∪ Used)
  set B := (F \ S).biUnion fun e' => trunkSetSym2 p q n r e' E0 (st p q) \ (VsetH2 p q n ∪ Used)
  set Iso := isoVH2 p q n r F E0
  have hA'_sub_W : ∀ e ∈ S, A' e ⊆ Wout := by
    intro e he w hw
    obtain ⟨hwP, hwNotV⟩ := Finset.mem_sdiff.mp (hA'_sub e he hw)
    have hwNotU : w ∉ Used := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwP).1).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwNotV, hwNotU]⟩
  have hB_sub_W : B ⊆ Wout := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨e', _, hw'⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, (Finset.mem_sdiff.mp hw').2⟩
  have hdisjA' : (S : Set (Sym2 (Fin n))).PairwiseDisjoint A' := by
    intro e1 he1 e2 he2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := (Finset.mem_sdiff.mp (hA'_sub e1 he1 hw1)).1
    have h2 := (Finset.mem_sdiff.mp (hA'_sub e2 he2 hw2)).1
    exact (Finset.mem_filter.mp h1).2 e2 (hSF he2) hne.symm (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1
  have hA'B : ∀ e ∈ S, Disjoint (A' e) B := by
    intro e he
    rw [Finset.disjoint_left]
    intro w hwA hwB
    have h1 := (Finset.mem_sdiff.mp (hA'_sub e he hwA)).1
    rcases Finset.mem_biUnion.mp hwB with ⟨e', he', hw'⟩
    obtain ⟨he'F, he'NotS⟩ := Finset.mem_sdiff.mp he'
    have hne : e' ≠ e := fun h => he'NotS (h ▸ he)
    exact (Finset.mem_filter.mp h1).2 e' he'F hne (Finset.mem_sdiff.mp hw').1
  -- Disjoint star edge sets `U v ⊆ Ucut E0` for `v ∈ Iso`
  set Wsub := S.biUnion A' ∪ B
  have hWsub_W : Wsub ⊆ Wout := Finset.union_subset (Finset.biUnion_subset.mpr hA'_sub_W) hB_sub_W
  let U : Fin n → Finset (Sym2 (Fin n)) := fun v => Wsub.image (fun w => s(v, w))
  have hU_sub_cut : ∀ v ∈ Iso, U v ⊆ Ucut E0 := by
    intro v hv e he
    rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    have hwW : w ∈ Wout := hWsub_W hw
    have hvV : v ∈ VsetH2 p q n := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
    have hvw : v ≠ w := fun h => (Finset.mem_sdiff.mp hwW).2 (Finset.mem_union_left _ (h ▸ hvV))
    exact (mem_crossCut_iff hvw).mpr (Or.inl ⟨hv, hwW⟩)
  have hU : ∀ v ∈ Iso, U v ⊆ allEdges n := fun v hv => (hU_sub_cut v hv).trans (crossCut_subset_allEdges n _ _)
  have hdisjU : (Iso : Set (Fin n)).PairwiseDisjoint U := by
    intro v1 hv1 v2 hv2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨w1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨w2, hw2, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne h1.symm
    · have hv1V : v1 ∈ VsetH2 p q n := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv1).1).1
      exact (Finset.mem_sdiff.mp (hWsub_W hw2)).2 (Finset.mem_union_left _ (h2 ▸ hv1V))
  -- Realization predicate on `E ∩ U v`
  let P : Fin n → Finset (Sym2 (Fin n)) → Prop := fun v E =>
    (∀ e ∈ S, ∃ w ∈ A' e, s(v, w) ∈ E) ∧ (∀ w ∈ B, s(v, w) ∉ E)
  have hsub_ev : {G : SimpleGraph (Fin n) | Bad E0 (edgeFinset n G ∩ Ucut E0)} ⊆
      {G | ∀ v ∈ Iso, ¬ P v (edgeFinset n G ∩ U v)} := by
    intro G hG v hv hPv
    dsimp only [Bad, Set.mem_ofPred_eq] at hG
    apply hG
    refine ⟨v, hv, fun e he => ?_⟩
    have hsubI : edgeFinset n G ∩ Ucut E0 ⊆ Ucut E0 := Finset.inter_subset_right
    rw [htrunk_inv _ hsubI e he]
    constructor
    · rintro ⟨w, hwT, hvw⟩
      by_contra heNotS
      have heFS : e ∈ F \ S := Finset.mem_sdiff.mpr ⟨he, heNotS⟩
      by_cases hwVU : w ∈ VsetH2 p q n ∪ Used
      · rcases Finset.mem_union.mp hvw with hvw0 | hvwI
        · exact (Finset.mem_filter.mp hv).2 w hwVU hvw0
        · obtain ⟨u1, hu1, u2, hu2, heq⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hvwI).2).2
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact (Finset.mem_sdiff.mp hu2).2 (h2 ▸ hwVU)
          · have hvV : v ∈ VsetH2 p q n := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
            exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_union_left _ (h1 ▸ hvV))
      · have hwB : w ∈ B := Finset.mem_biUnion.mpr ⟨e, heFS, Finset.mem_sdiff.mpr ⟨hwT, hwVU⟩⟩
        have hmemU : s(v, w) ∈ U v := Finset.mem_image_of_mem _ (Finset.mem_union_right _ hwB)
        have hmemCut : s(v, w) ∈ Ucut E0 := hU_sub_cut v hv hmemU
        rcases Finset.mem_union.mp hvw with hvw0 | hvwI
        · exact Finset.disjoint_right.mp hdisj0 hmemCut hvw0
        · exact hPv.2 w hwB (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvwI).1, hmemU⟩)
    · intro heS
      obtain ⟨w, hwA, hvw⟩ := hPv.1 e heS
      have hwT : w ∈ trunkSetSym2 p q n r e E0 (st p q) :=
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hA'_sub e heS hwA)).1).1).1
      exact ⟨w, hwT, Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hvw).1, hU_sub_cut v hv (Finset.mem_inter.mp hvw).2⟩)⟩
  refine (measureReal_mono hsub_ev (measure_ne_top _ _)).trans ?_
  rw [binomialRandom_real_indep_finset n pr Iso U hU hdisjU (fun v E => ¬ P v E)]
  -- Lower bound each vertex's success probability by `qHitH2 p q M`
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnpq_pr : (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) * (pr : ℝ) = 1 := by
    rw [hpr, ← Real.rpow_add hn_pos]; simp
  have hpr_half : (pr : ℝ) ≤ 1 / 2 := by
    have h1 : (pr : ℝ) = ((n : ℝ) ^ ((p : ℝ) / (q : ℝ)))⁻¹ := by
      rw [hpr, Real.rpow_neg hn_pos.le]
    rw [h1]
    have hpos : (0 : ℝ) < (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by positivity
    rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hmA_pr_le : (mA : ℝ) * (pr : ℝ) ≤ 1 / 2 := by
    have hfl : (mA : ℝ) ≤ cT p q (st p q) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
      Nat.floor_le (by have := cT_pos p q (st p q); positivity)
    calc (mA : ℝ) * (pr : ℝ)
      _ ≤ (cT p q (st p q) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) * (pr : ℝ) :=
          mul_le_mul_of_nonneg_right hfl pr.2.1
      _ = cT p q (st p q) * ((n : ℝ) ^ ((p : ℝ) / (q : ℝ)) * (pr : ℝ)) := by ring
      _ = cT p q (st p q) := by rw [hnpq_pr, mul_one]
      _ ≤ 1 / 32 := cT_le_half p q (st p q)
      _ ≤ 1 / 2 := by norm_num
  have hmA_pr_ge : (1 : ℝ) / 2 * cT p q (st p q) ≤ (mA : ℝ) * (pr : ℝ) := by
    have hfl := Nat.lt_floor_add_one (cT p q (st p q) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)))
    have hge : (1 : ℝ) / 2 * (cT p q (st p q) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) ≤ (mA : ℝ) := by
      change cT p q (st p q) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) < (mA : ℝ) + 1 at hfl
      linarith
    calc (1 : ℝ) / 2 * cT p q (st p q)
      _ = (1 : ℝ) / 2 * (cT p q (st p q) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) * (pr : ℝ) := by
          rw [mul_assoc, mul_assoc, hnpq_pr, mul_one]
      _ ≤ (mA : ℝ) * (pr : ℝ) := mul_le_mul_of_nonneg_right hge pr.2.1
  have hB_pr : (B.card : ℝ) * (pr : ℝ) ≤ (M : ℝ) * CT p q (st p q) := by
    have h1 : (B.card : ℝ) ≤ ∑ e' ∈ F \ S, ((trunkSetSym2 p q n r e' E0 (st p q)).card : ℝ) := by
      have ha : B.card ≤ ∑ e' ∈ F \ S, (trunkSetSym2 p q n r e' E0 (st p q) \ (VsetH2 p q n ∪ Used)).card :=
        Finset.card_biUnion_le
      have hb : ∑ e' ∈ F \ S, (trunkSetSym2 p q n r e' E0 (st p q) \ (VsetH2 p q n ∪ Used)).card ≤
          ∑ e' ∈ F \ S, (trunkSetSym2 p q n r e' E0 (st p q)).card :=
        Finset.sum_le_sum fun e' _ => Finset.card_le_card Finset.sdiff_subset
      exact_mod_cast ha.trans hb
    have h2 : ∑ e' ∈ F \ S, ((trunkSetSym2 p q n r e' E0 (st p q)).card : ℝ) ≤
        (M : ℝ) * (CT p q (st p q) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) := by
      calc ∑ e' ∈ F \ S, ((trunkSetSym2 p q n r e' E0 (st p q)).card : ℝ)
        _ ≤ ∑ _e' ∈ F \ S, (CT p q (st p q) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) :=
            Finset.sum_le_sum fun e' he' => hT_card0 e' (Finset.mem_sdiff.mp he').1
        _ = ((F \ S).card : ℝ) * (CT p q (st p q) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * (CT p q (st p q) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by have := CT_pos p q (st p q); positivity)
            exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hFM
    calc (B.card : ℝ) * (pr : ℝ)
      _ ≤ ((M : ℝ) * (CT p q (st p q) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)))) * (pr : ℝ) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) pr.2.1
      _ = (M : ℝ) * CT p q (st p q) * ((n : ℝ) ^ ((p : ℝ) / (q : ℝ)) * (pr : ℝ)) := by ring
      _ = (M : ℝ) * CT p q (st p q) := by rw [hnpq_pr, mul_one]
  have heach_v : ∀ v ∈ Iso,
      (SimpleGraph.binomialRandom (Fin n) pr).real {G | ¬ P v (edgeFinset n G ∩ U v)} ≤
        1 - qHitH2 p q M := by
    intro v hv
    have hvV : v ∈ VsetH2 p q n := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
    have hvA : ∀ e ∈ S, v ∉ A' e := fun e he h =>
      (Finset.mem_sdiff.mp (hA'_sub_W e he h)).2 (Finset.mem_union_left _ hvV)
    have hvB : v ∉ B := fun h =>
      (Finset.mem_sdiff.mp (hB_sub_W h)).2 (Finset.mem_union_left _ hvV)
    have hcomp : {G : SimpleGraph (Fin n) | ¬ P v (edgeFinset n G ∩ U v)} =
        ({G : SimpleGraph (Fin n) | P v (edgeFinset n G ∩ U v)})ᶜ := by
      ext G; simp
    have h1_univ : (SimpleGraph.binomialRandom (Fin n) pr).real Set.univ = 1 := by
      simp [MeasureTheory.measureReal_def]
    rw [hcomp, MeasureTheory.measureReal_compl (Prob.measurableSet_of_fin n _), h1_univ]
    have hset_v : {G : SimpleGraph (Fin n) | P v (edgeFinset n G ∩ U v)} =
        {G | (∀ e ∈ S, ∃ w ∈ A' e, s(v, w) ∈ edgeFinset n G) ∧
          (∀ w ∈ B, s(v, w) ∉ edgeFinset n G)} := by
      ext G; simp only [Set.mem_ofPred_eq, P, Finset.mem_inter]
      refine and_congr ?_ ?_
      · refine forall₂_congr fun e he => exists_congr fun w => and_congr_right fun hw => ?_
        exact ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he, hw⟩))⟩⟩
      · refine forall₂_congr fun w hw => not_congr ?_
        exact ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_right _ hw)⟩⟩
    rw [hset_v, prob_vertex_realizes_exact pr v S A' B hvA hdisjA' hvB hA'B]
    have hprod_ge : ((1 : ℝ) / 4 * cT p q (st p q)) ^ M ≤
        ∏ e ∈ S, (1 - (1 - (pr : ℝ)) ^ (A' e).card) := by
      have hfactor : ∀ e ∈ S, (1 : ℝ) / 4 * cT p q (st p q) ≤ 1 - (1 - (pr : ℝ)) ^ (A' e).card := by
        intro e he
        rw [hA'_card e he]
        have h := one_sub_pow_ge_half_mul pr.2.1 pr.2.2 mA hmA_pr_le
        linarith
      have hc4_nn : (0 : ℝ) ≤ (1 : ℝ) / 4 * cT p q (st p q) := by
        have := cT_pos p q (st p q); positivity
      have hc4_le1 : (1 : ℝ) / 4 * cT p q (st p q) ≤ 1 := by
        have := cT_le_half p q (st p q); linarith
      have hSM : S.card ≤ M := (Finset.card_le_card hSF).trans hFM
      calc ((1 : ℝ) / 4 * cT p q (st p q)) ^ M
        _ ≤ ((1 : ℝ) / 4 * cT p q (st p q)) ^ S.card := pow_le_pow_of_le_one hc4_nn hc4_le1 hSM
        _ = ∏ _e ∈ S, ((1 : ℝ) / 4 * cT p q (st p q)) := by rw [Finset.prod_const]
        _ ≤ ∏ e ∈ S, (1 - (1 - (pr : ℝ)) ^ (A' e).card) :=
            prod_le_prod_of_nonneg S _ _ (fun _ _ => hc4_nn) hfactor
    have hB_ge : Real.exp (-2 * (M : ℝ) * CT p q (st p q)) ≤ (1 - (pr : ℝ)) ^ B.card := by
      calc Real.exp (-2 * (M : ℝ) * CT p q (st p q))
        _ ≤ Real.exp (-2 * ((B.card : ℝ) * (pr : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-2 * (pr : ℝ))) ^ B.card := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - (pr : ℝ)) ^ B.card :=
            pow_le_pow_left₀ (Real.exp_nonneg _) (exp_neg_two_mul_le_one_sub pr.2.1 hpr_half) _
    have hq_le : qHitH2 p q M ≤
        (∏ e ∈ S, (1 - (1 - (pr : ℝ)) ^ (A' e).card)) * (1 - (pr : ℝ)) ^ B.card := by
      unfold qHitH2
      exact mul_le_mul hprod_ge hB_ge (Real.exp_nonneg _)
        (Finset.prod_nonneg fun e he => by
          have := one_sub_pow_ge_half_mul pr.2.1 pr.2.2 mA hmA_pr_le
          rw [hA'_card e he]; linarith [cT_pos p q (st p q)])
    linarith
  have hiso_ge : (1 : ℝ) / 40 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (Iso.card : ℝ) :=
    card_isoVH2_ge hp hpq hn hnpq hbigV r F E0 hE0_sub hIso0 hDegV0 hS_card0
  calc ∏ v ∈ Iso, (SimpleGraph.binomialRandom (Fin n) pr).real {G | ¬ P v (edgeFinset n G ∩ U v)}
    _ ≤ ∏ _v ∈ Iso, (1 - qHitH2 p q M) :=
        prod_le_prod_of_nonneg Iso _ _ (fun _ _ => ENNReal.toReal_nonneg) heach_v
    _ = (1 - qHitH2 p q M) ^ Iso.card := by rw [Finset.prod_const]
    _ ≤ (Real.exp (-qHitH2 p q M)) ^ Iso.card := by
        refine pow_le_pow_left₀ (by linarith [qHitH2_le_one p q M]) ?_ _
        linarith [Real.add_one_le_exp (-qHitH2 p q M)]
    _ = Real.exp (-qHitH2 p q M * (Iso.card : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(1 : ℝ) / 40 * qHitH2 p q M * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        have hqpos := (qHitH2_pos p q M).le
        nlinarith

/-! ## Part 4: Main Pair-Universality Failure Bound (`prob_univ_fail_h2_le`) -/

/-- Main pair-universality failure bound for `relPredH2 p q` on `G(n, n^{-p/q})`:
under `32 ≤ n^{p/q}`, `80 * Cused p q M ≤ n^{1/(2q)}`, and `2 ≤ cT(st) * n^{p/q}`,
the failure probability of `UnivPairs (evalRel (relPredH2 p q) G) M` is bounded by the
sum of the 4 global failure bounds plus the union bound over `(r, F, S)`. -/
theorem prob_univ_fail_h2_le {p q n M : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    (hnpq : (32 : ℝ) ≤ (n : ℝ) ^ ((p : ℝ) / (q : ℝ)))
    (hbigV : 80 * Cused p q M ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))))
    (hcT_big : 2 ≤ cT p q (st p q) * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) | ¬ UnivPairs (evalRel (relPredH2 p q) G) M} ≤
      (n : ℝ) * Real.exp (-((n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)))) +
      Real.exp (-(1 : ℝ) / 128 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) +
      (n : ℝ) * Real.exp (-(1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ)))) +
      (n : ℝ) ^ (krH2 p q + 2) * ((tx p q + st p q + 2 : ℕ) : ℝ) *
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) +
      (n : ℝ) ^ (krH2 p q) * ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M *
        ((M : ℝ) * ((2 * tx p q + st p q + 3 : ℕ) : ℝ) *
          Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) +
         Real.exp (-(1 : ℝ) / 40 * qHitH2 p q M * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)))) := by
  have hbig : 20 * Cused p q M ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
    have hhalf_le : (n : ℝ) ^ ((1 : ℝ) / (2 * (q : ℝ))) ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      rw [div_le_div_iff₀ (by positivity) hq_pos]; linarith
    have hCpos := (Cused_pos (p := p) (q := q) hM).le
    linarith
  let Idx := (Fin (krH2 p q) → Fin n) × (Fin M → Option (Fin n × Fin n)) × (Fin M → Bool)
  let Fof : (Fin M → Option (Fin n × Fin n)) → Finset (Sym2 (Fin n)) := fun g =>
    (Finset.univ.filter (fun i : Fin M => (g i).isSome)).image
      (fun i => match g i with | some uv => s(uv.1, uv.2) | none => s(⟨0, by omega⟩, ⟨0, by omega⟩))
  let Sof : (Fin M → Option (Fin n × Fin n)) → (Fin M → Bool) → Finset (Sym2 (Fin n)) := fun g mask =>
    (Finset.univ.filter (fun i : Fin M => (g i).isSome ∧ mask i = true)).image
      (fun i => match g i with | some uv => s(uv.1, uv.2) | none => s(⟨0, by omega⟩, ⟨0, by omega⟩))
  have hFof_card : ∀ g, (Fof g).card ≤ M := fun g =>
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  have hSof_sub : ∀ g mask, Sof g mask ⊆ Fof g := by
    intro g mask e he
    rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩)
  let BadIdx : Idx → SimpleGraph (Fin n) → Prop := fun ⟨r, g, mask⟩ G =>
    Function.Injective r ∧
    (∀ e ∈ Fof g, ¬ e.IsDiag) ∧
    (∀ e ∈ Fof g, ∀ i, r i ∉ e) ∧
    GoodMaxDeg p q n (edgeFinset n G) ∧ GoodIsoV p q n (edgeFinset n G) ∧
    GoodDegV p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
    (¬ GoodPrivT p q n r (Fof g) (edgeFinset n G) (st p q) ∨
      (GoodPrivT p q n r (Fof g) (edgeFinset n G) (st p q) ∧
       ¬ ∃ v ∈ isoVH2 p q n r (Fof g) (edgeFinset n G),
         ∀ e ∈ Fof g, ((∃ w ∈ trunkSetSym2 p q n r e (edgeFinset n G) (st p q),
           s(v, w) ∈ edgeFinset n G) ↔ e ∈ Sof g mask)))
  have hcover : {G : SimpleGraph (Fin n) | ¬ UnivPairs (evalRel (relPredH2 p q) G) M} ⊆
      ({G | ¬ GoodMaxDeg p q n (edgeFinset n G)} ∪
       {G | ¬ GoodIsoV p q n (edgeFinset n G)} ∪
       {G | ¬ GoodDegV p q n (edgeFinset n G)} ∪
       {G | ¬ GoodAllLayers p q n (edgeFinset n G)}) ∪
      ⋃ idx ∈ (Finset.univ : Finset Idx), {G | BadIdx idx G} := by
    intro G hG
    by_cases hMax : GoodMaxDeg p q n (edgeFinset n G)
    · by_cases hIso : GoodIsoV p q n (edgeFinset n G)
      · by_cases hDegV : GoodDegV p q n (edgeFinset n G)
        · by_cases hAll : GoodAllLayers p q n (edgeFinset n G)
          · refine Set.mem_union_right _ ?_
            simp only [Set.mem_ofPred_eq, UnivPairs, not_forall] at hG
            obtain ⟨r, hr, F, hFM, hFdiag, hFr, f, hnof⟩ := hG
            -- Enumerate `F` via `g : Fin M → Option (Fin n × Fin n)` and `mask : Fin M → Bool`
            let L : List (Sym2 (Fin n)) := F.toList
            have hLlen : L.length = F.card := Finset.length_toList F
            have hLmem : ∀ e, e ∈ L ↔ e ∈ F := fun e => Finset.mem_toList
            have hex_pair : ∀ e : Sym2 (Fin n), ∃ uv : Fin n × Fin n, s(uv.1, uv.2) = e := by
              intro e; induction e using Sym2.ind with | _ a b => exact ⟨(a, b), rfl⟩
            let g : Fin M → Option (Fin n × Fin n) := fun i =>
              if h : i.val < L.length then some (hex_pair (L.get ⟨i.val, h⟩)).choose else none
            let mask : Fin M → Bool := fun i =>
              if h : i.val < L.length then f (L.get ⟨i.val, h⟩) else false
            have hFg : Fof g = F := by
              ext e; simp only [Fof, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, hi, rfl⟩
                by_cases h : i.val < L.length
                · simp only [g, h, ↓reduceDIte]
                  rw [(hex_pair (L.get ⟨i.val, h⟩)).choose_spec]
                  exact (hLmem _).mp (List.get_mem L ⟨i.val, h⟩)
                · simp only [g, h, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true] at hi
              · intro heF
                obtain ⟨⟨k, hk⟩, hget⟩ := List.mem_iff_get.mp ((hLmem e).mpr heF)
                have hkM : k < M := lt_of_lt_of_le hk (by omega)
                refine ⟨⟨k, hkM⟩, ?_, ?_⟩
                · simp [g, hk]
                · simp only [g, hk, ↓reduceDIte]
                  rw [(hex_pair (L.get ⟨k, hk⟩)).choose_spec, hget]
            have hSg : Sof g mask = F.filter (fun e => f e = true) := by
              ext e; simp only [Sof, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, ⟨hi, hmi⟩, rfl⟩
                by_cases h : i.val < L.length
                · simp only [g, mask, h, ↓reduceDIte] at hmi ⊢
                  rw [(hex_pair (L.get ⟨i.val, h⟩)).choose_spec]
                  exact ⟨(hLmem _).mp (List.get_mem L ⟨i.val, h⟩), hmi⟩
                · simp only [g, h, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true] at hi
              · rintro ⟨heF, hfe⟩
                obtain ⟨⟨k, hk⟩, hget⟩ := List.mem_iff_get.mp ((hLmem e).mpr heF)
                have hkM : k < M := lt_of_lt_of_le hk (by omega)
                refine ⟨⟨k, hkM⟩, ?_, ?_⟩
                · simp only [g, mask, hk, ↓reduceDIte, Option.isSome_some, true_and]
                  rw [hget]; exact hfe
                · simp only [g, hk, ↓reduceDIte]
                  rw [(hex_pair (L.get ⟨k, hk⟩)).choose_spec, hget]
            refine Set.mem_biUnion (Finset.mem_univ (r, g, mask)) ?_
            refine ⟨hr, hFg ▸ hFdiag, hFg ▸ hFr, hMax, hIso, hDegV, hAll, ?_⟩
            by_cases hPT : GoodPrivT p q n r (Fof g) (edgeFinset n G) (st p q)
            · refine Or.inr ⟨hPT, ?_⟩
              rintro ⟨v, _, hv⟩
              apply hnof
              refine ⟨v, fun x y hxy => ?_⟩
              have hxyg : s(x, y) ∈ Fof g := hFg.symm ▸ hxy
              have hiff := hv s(x, y) hxyg
              rw [hSg, Finset.mem_filter] at hiff
              rw [evalRel_relPredH2]
              have heq_ex : (∃ u ∈ trunkSet p q n r x y (edgeFinset n G) (st p q), G.Adj u v) ↔
                  (∃ w ∈ trunkSetSym2 p q n r s(x, y) (edgeFinset n G) (st p q), s(v, w) ∈ edgeFinset n G) := by
                simp only [trunkSetSym2_mk]
                refine exists_congr fun w => and_congr_right fun _ => ?_
                rw [mem_edgeFinset, G.adj_comm, SimpleGraph.mem_edgeSet]
              rw [heq_ex, hiff]
              exact ⟨And.right, fun h => ⟨hxy, h⟩⟩
            · exact Or.inl hPT
          · exact Set.mem_union_left _ (Set.mem_union_right _ hAll)
        · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ hDegV))
      · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ hIso)))
    · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hMax)))
  have hbad_idx : ∀ idx ∈ (Finset.univ : Finset Idx),
      (SimpleGraph.binomialRandom (Fin n) pr).real {G | BadIdx idx G} ≤
        (M : ℝ) * ((2 * tx p q + st p q + 3 : ℕ) : ℝ) *
          Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) +
        Real.exp (-(1 : ℝ) / 40 * qHitH2 p q M * (n : ℝ) ^ ((p : ℝ) / (q : ℝ))) := by
    rintro ⟨r, g, mask⟩ _
    by_cases hvalid : Function.Injective r ∧ (∀ e ∈ Fof g, ¬ e.IsDiag) ∧ (∀ e ∈ Fof g, ∀ i, r i ∉ e)
    · obtain ⟨hr, hFdiag, hFr⟩ := hvalid
      have hsub_or : {G : SimpleGraph (Fin n) | BadIdx (r, g, mask) G} ⊆
          {G | GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
            ¬ GoodPrivT p q n r (Fof g) (edgeFinset n G) (st p q)} ∪
          {G | GoodIsoV p q n (edgeFinset n G) ∧ GoodDegV p q n (edgeFinset n G) ∧
            GoodAllLayers p q n (edgeFinset n G) ∧ GoodPrivT p q n r (Fof g) (edgeFinset n G) (st p q) ∧
            ¬ ∃ v ∈ isoVH2 p q n r (Fof g) (edgeFinset n G),
              ∀ e ∈ Fof g, ((∃ w ∈ trunkSetSym2 p q n r e (edgeFinset n G) (st p q),
                s(v, w) ∈ edgeFinset n G) ↔ e ∈ Sof g mask)} := by
        intro G hG
        rcases hG.2.2.2.2.2.2.2 with hnotPT | ⟨hPT, hno⟩
        · exact Or.inl ⟨hG.2.2.2.1, hG.2.2.2.2.2.2.1, hnotPT⟩
        · exact Or.inr ⟨hG.2.2.2.2.1, hG.2.2.2.2.2.1, hG.2.2.2.2.2.2.1, hPT, hno⟩
      refine (measureReal_mono hsub_or (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
      · exact prob_not_GoodPrivT_le hp hpq hcop hn hM pr hpr r hr (Fof g) (hFof_card g) hFdiag hFr hbig
      · exact prob_cond_isoV_fail_le hp hpq hcop hn hM pr hpr hnpq hbigV hcT_big
          r hr (Fof g) (Sof g mask) (hFof_card g) (hSof_sub g mask) hFdiag hFr
    · have hempty : {G : SimpleGraph (Fin n) | BadIdx (r, g, mask) G} = ∅ := by
        ext G; simp only [BadIdx, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hG; exact hvalid ⟨hG.1, hG.2.1, hG.2.2.1⟩
      rw [hempty, measureReal_empty]; positivity
  have hsum_idx : (SimpleGraph.binomialRandom (Fin n) pr).real
      (⋃ idx ∈ (Finset.univ : Finset Idx), {G | BadIdx idx G}) ≤
      (n : ℝ) ^ (krH2 p q) * ((n * n + 1 : ℕ) : ℝ) ^ M * (2 : ℝ) ^ M *
        ((M : ℝ) * ((2 * tx p q + st p q + 3 : ℕ) : ℝ) *
          Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) +
         Real.exp (-(1 : ℝ) / 40 * qHitH2 p q M * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)))) := by
    refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
    calc ∑ idx ∈ (Finset.univ : Finset Idx),
          (SimpleGraph.binomialRandom (Fin n) pr).real {G | BadIdx idx G}
      _ ≤ ∑ _idx ∈ (Finset.univ : Finset Idx), _ := Finset.sum_le_sum hbad_idx
      _ = ((Fintype.card Idx : ℕ) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by
          congr 1
          simp only [Idx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_option, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_add]
          ring
  have h1 := measureReal_mono (μ := SimpleGraph.binomialRandom (Fin n) pr) hcover (measure_ne_top _ _)
  have h2 := measureReal_union_le (μ := SimpleGraph.binomialRandom (Fin n) pr)
    ({G : SimpleGraph (Fin n) | ¬ GoodMaxDeg p q n (edgeFinset n G)} ∪
     {G | ¬ GoodIsoV p q n (edgeFinset n G)} ∪
     {G | ¬ GoodDegV p q n (edgeFinset n G)} ∪
     {G | ¬ GoodAllLayers p q n (edgeFinset n G)})
    (⋃ idx ∈ (Finset.univ : Finset Idx), {G | BadIdx idx G})
  have h3 := measureReal_union_le (μ := SimpleGraph.binomialRandom (Fin n) pr)
    ({G : SimpleGraph (Fin n) | ¬ GoodMaxDeg p q n (edgeFinset n G)} ∪
     {G | ¬ GoodIsoV p q n (edgeFinset n G)} ∪
     {G | ¬ GoodDegV p q n (edgeFinset n G)})
    {G | ¬ GoodAllLayers p q n (edgeFinset n G)}
  have h4 := measureReal_union_le (μ := SimpleGraph.binomialRandom (Fin n) pr)
    ({G : SimpleGraph (Fin n) | ¬ GoodMaxDeg p q n (edgeFinset n G)} ∪
     {G | ¬ GoodIsoV p q n (edgeFinset n G)})
    {G | ¬ GoodDegV p q n (edgeFinset n G)}
  have h5 := measureReal_union_le (μ := SimpleGraph.binomialRandom (Fin n) pr)
    {G : SimpleGraph (Fin n) | ¬ GoodMaxDeg p q n (edgeFinset n G)}
    {G | ¬ GoodIsoV p q n (edgeFinset n G)}
  have hg1 := prob_not_GoodMaxDeg_le (by omega : 1 ≤ q) hn pr hpr
  have hg2 := prob_not_GoodIsoV_le (by omega : 1 ≤ q) hn pr hpr hnpq
  have hg3 := prob_not_GoodDegV_le (by omega : 1 ≤ q) hn pr hpr
  have hg4 := prob_not_GoodAllLayers_le hp hpq hcop hn pr hpr
  linarith

end ShelahSpencerZeroOneLaw.H2Univ
