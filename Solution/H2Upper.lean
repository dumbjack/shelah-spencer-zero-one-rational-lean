module

public import Mathlib
public import Solution.ProbBounds
public import Solution.LogicTower
public import Solution.H1
public import Solution.H2Balanced

/-!
# Upper Bound (`UPPER`) for `H2` (`2 ≤ p < q`)

Proves `prob_upper_fail_h2_le`: in `G(n, n^{-p/q})`, the probability that there exists a
root tuple `X : Fin (3 * (q - p)) → Fin n` with `|nbhdSetH2 hp G X| > K_max`
is at most
  `n^{k_n} / r0! + n^{k_n} * r0 * ((2 * P * (r0 + t))^P * n^{-1/Q})^t`,
where `P = 3 * p`, `Q = 3 * q`, `k_n = 3 * (q - p)`, and `P * (r0 + t) ≤ K_max`.
-/

@[expose] public section

open FirstOrder Filter MeasureTheory Finset unitInterval
open scoped Classical

namespace ShelahSpencerZeroOneLaw.H2Upper

open ShelahSpencerZeroOneLaw.H1
open ShelahSpencerZeroOneLaw.LogicTower
open ShelahSpencerZeroOneLaw.H2Balanced

/-! ## Part 1: Extension Edge Sets and New-Edge Lower Bound -/

/-- Shorthand for the neighborhood set of `X` under `nbhdPredH2 p q hp`. -/
noncomputable abbrev nbhdSetH2 {p q n : ℕ} (hp : 2 ≤ p) (G : SimpleGraph (Fin n))
    (X : Fin (3 * (q - p)) → Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun z => evalNbhd (nbhdPredH2 p q hp) G X z)

lemma binomialRandom_real_mono_biUnion {α : Type*} {n : ℕ} (pr : I)
    (S : Finset α) (A : Set (SimpleGraph (Fin n))) (B : α → Set (SimpleGraph (Fin n)))
    (hsub : A ⊆ ⋃ x ∈ S, B x) :
    (SimpleGraph.binomialRandom (Fin n) pr).real A ≤
      ∑ x ∈ S, (SimpleGraph.binomialRandom (Fin n) pr).real (B x) :=
  (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le S B)

lemma binomialRandom_real_forall_edges {n : ℕ} (pr : I)
    (E : Finset (Sym2 (Fin n))) (hE : E ⊆ allEdges n) :
    (SimpleGraph.binomialRandom (Fin n) pr).real {G | ∀ e ∈ E, e ∈ G.edgeFinset} =
      (pr : ℝ) ^ E.card := by
  have hset : {G : SimpleGraph (Fin n) | ∀ e ∈ E, e ∈ G.edgeFinset} =
      {G | E ⊆ edgeFinset n G} := by
    ext G
    simp only [Set.mem_ofPred_eq, Finset.subset_iff, edgeFinset, Finset.mem_filter,
      SimpleGraph.mem_edgeFinset]
    exact ⟨fun h e he => ⟨hE he, h e he⟩, fun h e he => (h he).2⟩
  rw [hset]
  exact binomialRandom_real_all_edges n pr E hE

/-- Valid extension `z : Fin (3 * p) → Fin n` of root tuple `X : Fin (3 * (q - p)) → Fin n` in `G`. -/
def IsValidExtH2 {p q n : ℕ} (hp : 2 ≤ p) (G : SimpleGraph (Fin n))
    (X : Fin (3 * (q - p)) → Fin n) (z : Fin (3 * p) → Fin n) : Prop :=
  Function.Injective z ∧
  (∀ j : Fin (3 * p), ∀ t : Fin (3 * (q - p)), z j ≠ X t) ∧
  (∀ j : Fin (3 * p), G.Adj (z j) (z (cycNext (by omega : 0 < 3 * p) j))) ∧
  (∀ t : Fin (3 * (q - p)),
    G.Adj (X t) (z (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩)))

/-- Cycle edges of `z : Fin (3 * p) → Fin n`. -/
def cycEdgesH2 {p n : ℕ} (hp : 2 ≤ p) (z : Fin (3 * p) → Fin n) : Finset (Sym2 (Fin n)) :=
  Finset.univ.image (fun j : Fin (3 * p) => s(z j, z (cycNext (by omega : 0 < 3 * p) j)))

/-- Root edges between `X : Fin (3 * (q - p)) → Fin n` and `z : Fin (3 * p) → Fin n`. -/
noncomputable def rootEdgesFinsetH2 {p q n : ℕ} (hp : 2 ≤ p)
    (X : Fin (3 * (q - p)) → Fin n) (z : Fin (3 * p) → Fin n) : Finset (Sym2 (Fin n)) :=
  Finset.univ.image (fun t : Fin (3 * (q - p)) =>
    s(X t, z (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩)))

/-- Total edge set of an extension `(X, z)`. -/
noncomputable def extEdgesH2 {p q n : ℕ} (hp : 2 ≤ p)
    (X : Fin (3 * (q - p)) → Fin n) (z : Fin (3 * p) → Fin n) : Finset (Sym2 (Fin n)) :=
  cycEdgesH2 hp z ∪ rootEdgesFinsetH2 hp X z

lemma extEdgesH2_subset_allEdges {p q n : ℕ} (hp : 2 ≤ p)
    {X : Fin (3 * (q - p)) → Fin n} {z : Fin (3 * p) → Fin n}
    (hz : Function.Injective z)
    (hdisj : ∀ j : Fin (3 * p), ∀ t : Fin (3 * (q - p)), z j ≠ X t) :
    extEdgesH2 hp X z ⊆ allEdges n := by
  intro e he
  rw [extEdgesH2, Finset.mem_union] at he
  rcases he with hc | hr
  · rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
    rw [mem_allEdges, Sym2.mk_isDiag_iff]
    intro heq
    have hj := hz heq
    have hP3 : 3 ≤ 3 * p := by omega
    have hv : j.val = (j.val + 1) % (3 * p) := congrArg Fin.val hj
    have hjlt := j.isLt
    by_cases hlast : j.val + 1 < 3 * p
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : j.val + 1 = 3 * p := by omega
      rw [this, Nat.mod_self] at hv; omega
  · rcases Finset.mem_image.mp hr with ⟨t, _, rfl⟩
    rw [mem_allEdges, Sym2.mk_isDiag_iff]
    exact (hdisj _ t).symm

lemma disjoint_cycEdges_rootEdges {p q n : ℕ} (hp : 2 ≤ p)
    {X : Fin (3 * (q - p)) → Fin n} {z : Fin (3 * p) → Fin n}
    (hdisj : ∀ j : Fin (3 * p), ∀ t : Fin (3 * (q - p)), z j ≠ X t) :
    Disjoint (cycEdgesH2 hp z) (rootEdgesFinsetH2 hp X z) := by
  rw [Finset.disjoint_left]
  intro e hc hr
  rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
  rcases Finset.mem_image.mp hr with ⟨t, _, heq⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hdisj j t h1.symm
  · exact hdisj (cycNext (by omega : 0 < 3 * p) j) t h1.symm

lemma card_cycEdgesH2 {p n : ℕ} (hp : 2 ≤ p) {z : Fin (3 * p) → Fin n}
    (hz : Function.Injective z) :
    (cycEdgesH2 hp z).card = 3 * p := by
  rw [cycEdgesH2, Finset.card_image_of_injective]
  · simp
  · intro i j heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hz h1
    · exfalso
      have h1' := hz h1
      have h2' := hz h2
      have hP : 0 < 3 * p := by omega
      have hnext2 : cycNext hP (cycNext hP i) = i := by
        rw [h2', h1']
      have hv : ((i.val + 1) % (3 * p) + 1) % (3 * p) = i.val := congrArg Fin.val hnext2
      have hmod : (i.val + 2) % (3 * p) = i.val := by
        conv_rhs => rw [← hv]
        rw [show i.val + 2 = (i.val + 1) + 1 by ring, Nat.add_mod (i.val + 1) 1,
          Nat.mod_eq_of_lt (by omega : 1 < 3 * p)]
      have hilt := i.isLt
      by_cases h1lt : i.val + 2 < 3 * p
      · rw [Nat.mod_eq_of_lt h1lt] at hmod; omega
      · have : i.val + 2 = (i.val + 2 - 3 * p) + 3 * p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega

lemma card_rootEdgesFinsetH2 {p q n : ℕ} (hp : 2 ≤ p)
    {X : Fin (3 * (q - p)) → Fin n} {z : Fin (3 * p) → Fin n}
    (hX : Function.Injective X)
    (hdisj : ∀ j : Fin (3 * p), ∀ t : Fin (3 * (q - p)), z j ≠ X t) :
    (rootEdgesFinsetH2 hp X z).card = 3 * (q - p) := by
  rw [rootEdgesFinsetH2, Finset.card_image_of_injective]
  · simp
  · intro t1 t2 heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hX h1
    · exact absurd h1.symm (hdisj _ t1)

lemma card_extEdgesH2 {p q n : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    {X : Fin (3 * (q - p)) → Fin n} {z : Fin (3 * p) → Fin n}
    (hX : Function.Injective X) (hz : Function.Injective z)
    (hdisj : ∀ j : Fin (3 * p), ∀ t : Fin (3 * (q - p)), z j ≠ X t) :
    (extEdgesH2 hp X z).card = 3 * q := by
  rw [extEdgesH2, Finset.card_union_of_disjoint (disjoint_cycEdges_rootEdges hp hdisj),
    card_cycEdgesH2 hp hz, card_rootEdgesFinsetH2 hp hX hdisj]
  omega

lemma extEdgesH2_subset_edgeFinset_of_valid {p q n : ℕ} (hp : 2 ≤ p)
    {G : SimpleGraph (Fin n)} {X : Fin (3 * (q - p)) → Fin n} {z : Fin (3 * p) → Fin n}
    (hv : IsValidExtH2 hp G X z) :
    ∀ e ∈ extEdgesH2 hp X z, e ∈ G.edgeFinset := by
  intro e he
  rw [extEdgesH2, Finset.mem_union] at he
  rcases he with hc | hr
  · rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact hv.2.2.1 j
  · rcases Finset.mem_image.mp hr with ⟨t, _, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact hv.2.2.2 t

lemma disjoint_extEdgesH2_of_disjoint_range {p q n : ℕ} (hp : 2 ≤ p)
    {X : Fin (3 * (q - p)) → Fin n} {z1 z2 : Fin (3 * p) → Fin n}
    (hd1 : ∀ j t, z1 j ≠ X t) (_hd2 : ∀ j t, z2 j ≠ X t)
    (h12 : ∀ j1 j2, z1 j1 ≠ z2 j2) :
    Disjoint (extEdgesH2 hp X z1) (extEdgesH2 hp X z2) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  have hmem1 : ∃ j1, z1 j1 ∈ e := by
    rw [extEdgesH2, Finset.mem_union] at he1
    rcases he1 with hc | hr
    · rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩; exact ⟨j, by simp⟩
    · rcases Finset.mem_image.mp hr with ⟨t, _, rfl⟩
      exact ⟨rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩, by simp⟩
  rcases hmem1 with ⟨j1, hj1⟩
  rw [extEdgesH2, Finset.mem_union] at he2
  rcases he2 with hc | hr
  · rcases Finset.mem_image.mp hc with ⟨j2, _, rfl⟩
    rw [Sym2.mem_iff] at hj1
    rcases hj1 with h | h
    · exact h12 j1 j2 h
    · exact h12 j1 _ h
  · rcases Finset.mem_image.mp hr with ⟨t, _, rfl⟩
    rw [Sym2.mem_iff] at hj1
    rcases hj1 with h | h
    · exact hd1 j1 t h
    · exact h12 j1 _ h

/-- Key new-edge lower bound: if every edge in `E0` has both endpoints in `U ∪ range X`,
and `S_in = {j : Fin (3*p) | z j ∈ U}`, then `|extEdgesH2 X z \ E0| ≥ 3*q - totalEdgesH2 _ (3*q) S_in`. -/
lemma card_sdiff_extEdgesH2_ge {p q n : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    {X : Fin (3 * (q - p)) → Fin n} {z : Fin (3 * p) → Fin n}
    (hX : Function.Injective X) (hz : Function.Injective z)
    (hdisj : ∀ j : Fin (3 * p), ∀ t : Fin (3 * (q - p)), z j ≠ X t)
    {U : Finset (Fin n)} {E0 : Finset (Sym2 (Fin n))}
    (hE0 : ∀ e ∈ E0, ∀ v ∈ e, v ∈ U ∨ ∃ t, v = X t) :
    3 * q - totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) (Finset.univ.filter (fun j => z j ∈ U)) ≤
      (extEdgesH2 hp X z \ E0).card := by
  have hP : 0 < 3 * p := by omega
  let S_in : Finset (Fin (3 * p)) := Finset.univ.filter (fun j : Fin (3 * p) => z j ∈ U)
  have hinter_le : (extEdgesH2 hp X z ∩ E0).card ≤ totalEdgesH2 hP (3 * q) S_in := by
    let cycIn : Finset (Sym2 (Fin n)) :=
      (S_in.filter (fun j => cycPrev hP j ∈ S_in)).image (fun j => s(z (cycPrev hP j), z j))
    let rootIn : Finset (Sym2 (Fin n)) :=
      (Finset.univ.filter (fun t : Fin (3 * (q - p)) =>
        rootHostH2 (3 * p) (3 * q) hP ⟨t.val, by omega⟩ ∈ S_in)).image
        (fun t => s(X t, z (rootHostH2 (3 * p) (3 * q) hP ⟨t.val, by omega⟩)))
    have hsub : extEdgesH2 hp X z ∩ E0 ⊆ cycIn ∪ rootIn := by
      intro e he
      rw [Finset.mem_inter] at he
      rcases he with ⟨heExt, heE0⟩
      rw [extEdgesH2, Finset.mem_union] at heExt
      rw [Finset.mem_union]
      rcases heExt with hc | hr
      · left
        rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
        have hjU : z j ∈ U := by
          rcases hE0 _ heE0 (z j) (by simp) with h | ⟨t, ht⟩
          · exact h
          · exact absurd ht (hdisj j t)
        have hjnU : z (cycNext hP j) ∈ U := by
          rcases hE0 _ heE0 (z (cycNext hP j)) (by simp) with h | ⟨t, ht⟩
          · exact h
          · exact absurd ht (hdisj _ t)
        refine Finset.mem_image.mpr ⟨cycNext hP j, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjnU⟩, ?_⟩
          rw [cycPrev_cycNext]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjU⟩
        · rw [cycPrev_cycNext]
      · right
        rcases Finset.mem_image.mp hr with ⟨t, _, rfl⟩
        have hzU : z (rootHostH2 (3 * p) (3 * q) hP ⟨t.val, by omega⟩) ∈ U := by
          rcases hE0 _ heE0 (z (rootHostH2 (3 * p) (3 * q) hP ⟨t.val, by omega⟩)) (by simp) with h | ⟨t', ht'⟩
          · exact h
          · exact absurd ht' (hdisj _ t')
        exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzU⟩⟩, rfl⟩
    have hcyc_le : cycIn.card ≤ internalEdgesH2 hP S_in := Finset.card_image_le
    have hroot_le : rootIn.card ≤ rootEdgesH2 (3 * p) (3 * q) S_in := by
      have h1 : rootIn.card ≤
          (Finset.univ.filter (fun t : Fin (3 * (q - p)) =>
            rootHostH2 (3 * p) (3 * q) hP ⟨t.val, by omega⟩ ∈ S_in)).card := Finset.card_image_le
      have h2 : (Finset.univ.filter (fun t : Fin (3 * (q - p)) =>
            rootHostH2 (3 * p) (3 * q) hP ⟨t.val, by omega⟩ ∈ S_in)).card =
          (Finset.univ.filter (fun t : Fin (3 * q - 3 * p) =>
            rootHostH2 (3 * p) (3 * q) hP t ∈ S_in)).card := by
        refine Finset.card_bij (fun t _ => (⟨t.val, by omega⟩ : Fin (3 * q - 3 * p))) ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht
        · intro t1 _ t2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro t ht
          refine ⟨⟨t.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht
      rw [h2, card_roots_in_S hP S_in] at h1
      exact h1
    calc (extEdgesH2 hp X z ∩ E0).card
      _ ≤ (cycIn ∪ rootIn).card := Finset.card_le_card hsub
      _ ≤ cycIn.card + rootIn.card := Finset.card_union_le _ _
      _ ≤ internalEdgesH2 hP S_in + rootEdgesH2 (3 * p) (3 * q) S_in := Nat.add_le_add hcyc_le hroot_le
      _ = totalEdgesH2 hP (3 * q) S_in := rfl
  have hsdiff : (extEdgesH2 hp X z \ E0).card =
      (extEdgesH2 hp X z).card - (extEdgesH2 hp X z ∩ E0).card := by
    rw [Finset.card_sdiff, Finset.inter_comm]
  rw [hsdiff, card_extEdgesH2 hp hpq hX hz hdisj]
  dsimp only [S_in] at hinter_le
  omega

/-! ## Part 2: Exponent Bound from `strict_balance_h2` -/

lemma overlap_weight_le {p q n : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hn : 1 ≤ n)
    (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-(p : ℝ) / (q : ℝ)))
    (S_in : Finset (Fin (3 * p))) (hne : S_in.Nonempty) (hproper : S_in ≠ Finset.univ)
    {e_new : ℕ}
    (he : 3 * q - totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S_in ≤ e_new) :
    (n : ℝ) ^ (3 * p - S_in.card) * (pr : ℝ) ^ e_new ≤
      (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hQ_pos : (0 : ℝ) < (3 * q : ℝ) := by positivity
  have hsb := strict_balance_h2 (P := 3 * p) (Q := 3 * q) (by omega) (by omega) S_in hne hproper
  have htot_le : totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S_in ≤ 3 * q := by
    have hS_le : S_in.card ≤ 3 * p := by
      simpa using Finset.card_le_univ S_in
    have h1 : (3 * p) * totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S_in ≤ (3 * p) * (3 * q) := by
      have : S_in.card * (3 * q) ≤ (3 * p) * (3 * q) := Nat.mul_le_mul_right _ hS_le
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hS_le : S_in.card ≤ 3 * p := by simpa using Finset.card_le_univ S_in
  have hSQ_pos : 1 ≤ S_in.card * (3 * q) := by
    have hSne1 : 1 ≤ S_in.card := Finset.one_le_card.mpr hne
    nlinarith only [hSne1, hp, hpq]
  have hkey_nat : (3 * p - S_in.card) * (3 * q) + 1 ≤ (3 * p) * e_new := by
    have h1 : (3 * p) * (3 * q - totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S_in) ≤ (3 * p) * e_new :=
      Nat.mul_le_mul_left _ he
    have h2 : (3 * p) * (3 * q - totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S_in) +
        (3 * p) * totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S_in = (3 * p) * (3 * q) := by
      rw [← mul_add, Nat.sub_add_cancel htot_le]
    have h3 : (3 * p - S_in.card) * (3 * q) + S_in.card * (3 * q) = (3 * p) * (3 * q) := by
      rw [← add_mul, Nat.sub_add_cancel hS_le]
    omega
  have hpr_eq : (pr : ℝ) = (n : ℝ) ^ (-(3 * p : ℝ) / (3 * q : ℝ)) := by
    rw [hpr]; congr 1; field_simp
  rw [hpr_eq, ← Real.rpow_natCast (n : ℝ) (3 * p - S_in.card),
    ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
    ← Real.rpow_add hn_pos]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
  have hkey_real : ((3 * p - S_in.card : ℕ) : ℝ) * (3 * q : ℝ) + 1 ≤ (3 * p : ℝ) * (e_new : ℝ) := by
    exact_mod_cast hkey_nat
  have : ((3 * p - S_in.card : ℕ) : ℝ) + -(3 * p : ℝ) / (3 * q : ℝ) * (e_new : ℝ) =
      (((3 * p - S_in.card : ℕ) : ℝ) * (3 * q : ℝ) - (3 * p : ℝ) * (e_new : ℝ)) / (3 * q : ℝ) := by
    field_simp [hq_pos.ne']; ring
  rw [this, div_le_div_iff_of_pos_right hQ_pos]
  linarith only [hkey_real]

/-! ## Part 3: Case A (Pairwise Disjoint Extensions) and Case B (Overlapping Chain) -/

/-- Event that a fixed injective `X` has `r0` pairwise vertex-disjoint valid extensions
with strictly increasing `z_i(0)`. -/
def HasDisjointExtsH2 {p q n : ℕ} (hp : 2 ≤ p) (G : SimpleGraph (Fin n))
    (X : Fin (3 * (q - p)) → Fin n) (r0 : ℕ) : Prop :=
  ∃ zs : Fin r0 → Fin (3 * p) → Fin n,
    StrictMono (fun i => zs i ⟨0, by omega⟩) ∧
    (∀ i, IsValidExtH2 hp G X (zs i)) ∧
    (∀ i1 i2, i1 ≠ i2 → ∀ j1 j2, zs i1 j1 ≠ zs i2 j2)

lemma prob_hasDisjointExtsH2_le {p q n r0 : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hn : 1 ≤ n)
    (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-(p : ℝ) / (q : ℝ)))
    (X : Fin (3 * (q - p)) → Fin n) (hX : Function.Injective X) :
    (SimpleGraph.binomialRandom (Fin n) pr).real {G | HasDisjointExtsH2 hp G X r0} ≤
      1 / (Nat.factorial r0 : ℝ) := by
  let S_tup : Finset (Fin r0 → Fin (3 * p) → Fin n) :=
    Finset.univ.filter (fun zs =>
      StrictMono (fun i => zs i ⟨0, by omega⟩) ∧
      (∀ i, Function.Injective (zs i)) ∧
      (∀ i j t, zs i j ≠ X t) ∧
      (∀ i1 i2, i1 ≠ i2 → ∀ j1 j2, zs i1 j1 ≠ zs i2 j2))
  have hsub : {G : SimpleGraph (Fin n) | HasDisjointExtsH2 hp G X r0} ⊆
      ⋃ zs ∈ S_tup, {G | ∀ e ∈ Finset.univ.biUnion (fun i => extEdgesH2 hp X (zs i)),
        e ∈ G.edgeFinset} := by
    intro G ⟨zs, hmono, hval, hdisj⟩
    refine Set.mem_biUnion (x := zs) ?_ ?_
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono, fun i => (hval i).1,
        fun i j t => (hval i).2.1 j t, hdisj⟩
    · intro e he
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
      exact extEdgesH2_subset_edgeFinset_of_valid hp (hval i) e hei
  have hmono_m : (SimpleGraph.binomialRandom (Fin n) pr).real {G | HasDisjointExtsH2 hp G X r0} ≤
      ∑ zs ∈ S_tup, (SimpleGraph.binomialRandom (Fin n) pr).real
        {G | ∀ e ∈ Finset.univ.biUnion (fun i => extEdgesH2 hp X (zs i)), e ∈ G.edgeFinset} :=
    binomialRandom_real_mono_biUnion pr S_tup _ _ hsub
  -- For each `zs ∈ S_tup`, the union of edge sets has size `r0 * (3 * q)`,
  -- so its cylinder probability is `pr^(r0 * 3 * q) = n^(-3 * p * r0)`.
  have hterm : ∀ zs ∈ S_tup,
      (SimpleGraph.binomialRandom (Fin n) pr).real
        {G | ∀ e ∈ Finset.univ.biUnion (fun i => extEdgesH2 hp X (zs i)), e ∈ G.edgeFinset} =
      ((n : ℝ) ^ (3 * p * r0))⁻¹ := by
    intro zs hzs
    rcases (Finset.mem_filter.mp hzs).2 with ⟨_, hinj, hdisjX, hdisjZ⟩
    let E := Finset.univ.biUnion (fun i : Fin r0 => extEdgesH2 hp X (zs i))
    have hE_sub : E ⊆ allEdges n := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
      exact extEdgesH2_subset_allEdges hp (hinj i) (hdisjX i) hei
    have hE_card : E.card = r0 * (3 * q) := by
      rw [Finset.card_biUnion]
      · simp_rw [card_extEdgesH2 hp hpq hX (hinj _) (hdisjX _)]
        simp
      · intro i1 _ i2 _ hne
        exact disjoint_extEdgesH2_of_disjoint_range hp (hdisjX i1) (hdisjX i2) (hdisjZ i1 i2 hne)
    rw [binomialRandom_real_forall_edges pr E hE_sub, hE_card]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    rw [hpr, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast (n : ℝ) (3 * p * r0), ← Real.rpow_neg hn_pos.le]
    congr 1
    push_cast
    field_simp [hq_pos.ne']
  -- Bound `S_tup.card ≤ Nat.choose n r0 * n ^ ((3 * p - 1) * r0)`
  have hcard_le : (S_tup.card : ℝ) ≤ (n : ℝ) ^ (3 * p * r0) / (Nat.factorial r0 : ℝ) := by
    let S0 : Finset (Fin r0 → Fin n) := Finset.univ.filter StrictMono
    let Rest := Fin r0 → Fin (3 * p - 1) → Fin n
    let phi : (Fin r0 → Fin (3 * p) → Fin n) → (Fin r0 → Fin n) × Rest :=
      fun zs => (fun i => zs i ⟨0, by omega⟩, fun i j => zs i ⟨j.val + 1, by omega⟩)
    have hphi_inj : Set.InjOn phi (S_tup : Set _) := by
      intro zs1 _ zs2 _ heq
      have h1 : (phi zs1).1 = (phi zs2).1 := congrArg Prod.fst heq
      have h2 : (phi zs1).2 = (phi zs2).2 := congrArg Prod.snd heq
      funext i j
      by_cases hj0 : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj]; exact congrFun h1 i
      · have hval_eq : (j.val - 1) + 1 = j.val := by omega
        have hj : j = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext hval_eq.symm
        rw [hj]
        exact congrFun (congrFun h2 i) ⟨j.val - 1, by omega⟩
    have hphi_img : S_tup.image phi ⊆ S0 ×ˢ (Finset.univ : Finset Rest) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨zs, hzs, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hzs).2.1⟩, Finset.mem_univ _⟩
    have hS0_card : S0.card = Nat.choose n r0 := by
      have hbij : S0.card = (Finset.powersetCard r0 (Finset.univ : Finset (Fin n))).card := by
        refine Finset.card_bij (fun f _ => Finset.univ.image f) ?_ ?_ ?_
        · intro f hf
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2.injective]
          simp
        · intro f1 hf1 f2 hf2 heq
          have hm1 : StrictMono f1 := (Finset.mem_filter.mp hf1).2
          have hm2 : StrictMono f2 := (Finset.mem_filter.mp hf2).2
          funext i
          -- Strong induction on `i.val`: strictly monotone functions with the same image agree everywhere!
          have hagree : ∀ (k : ℕ) (hk : k < r0), f1 ⟨k, hk⟩ = f2 ⟨k, hk⟩ := by
            intro k
            induction k using Nat.strong_induction_on with
            | ind k ih =>
              intro hk
              have hmem1 : f1 ⟨k, hk⟩ ∈ Finset.univ.image f2 := by
                rw [← heq]; exact Finset.mem_image_of_mem f1 (Finset.mem_univ _)
              rcases Finset.mem_image.mp hmem1 with ⟨j2, _, hj2⟩
              have hj2_ge : k ≤ j2.val := by
                by_contra hlt; push Not at hlt
                have hprev := ih j2.val hlt j2.isLt
                have hlt1 : f1 j2 < f1 ⟨k, hk⟩ := hm1 (Fin.mk_lt_mk.mpr hlt)
                rw [hprev, hj2] at hlt1
                exact lt_irrefl _ hlt1
              have hmem2 : f2 ⟨k, hk⟩ ∈ Finset.univ.image f1 := by
                rw [heq]; exact Finset.mem_image_of_mem f2 (Finset.mem_univ _)
              rcases Finset.mem_image.mp hmem2 with ⟨j1, _, hj1⟩
              have hj1_ge : k ≤ j1.val := by
                by_contra hlt; push Not at hlt
                have hprev := ih j1.val hlt j1.isLt
                have hlt2 : f2 j1 < f2 ⟨k, hk⟩ := hm2 (Fin.mk_lt_mk.mpr hlt)
                rw [← hprev, hj1] at hlt2
                exact lt_irrefl _ hlt2
              have hle1 : f2 ⟨k, hk⟩ ≤ f1 ⟨k, hk⟩ := by
                rw [← hj2]; exact hm2.monotone (Fin.mk_le_mk.mpr hj2_ge)
              have hle2 : f1 ⟨k, hk⟩ ≤ f2 ⟨k, hk⟩ := by
                rw [← hj1]; exact hm1.monotone (Fin.mk_le_mk.mpr hj1_ge)
              exact le_antisymm hle2 hle1
          exact hagree i.val i.isLt
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          let emb := s.orderEmbOfFin hs.2
          refine ⟨emb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, emb.strictMono⟩, ?_⟩
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem s hs.2 i
          · intro hx
            have : x ∈ Set.range (s.orderEmbOfFin hs.2) := by
              rw [Finset.range_orderEmbOfFin]; exact hx
            exact this
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hcard_nat : S_tup.card ≤ Nat.choose n r0 * n ^ ((3 * p - 1) * r0) := by
      calc S_tup.card = (S_tup.image phi).card := (Finset.card_image_of_injOn hphi_inj).symm
        _ ≤ (S0 ×ˢ (Finset.univ : Finset Rest)).card := Finset.card_le_card hphi_img
        _ = S0.card * Fintype.card Rest := by rw [Finset.card_product, Finset.card_univ]
        _ = Nat.choose n r0 * n ^ ((3 * p - 1) * r0) := by
            rw [hS0_card]
            simp only [Rest, Fintype.card_fun, Fintype.card_fin]
            rw [← pow_mul, mul_comm]
    have hch : (Nat.choose n r0 : ℝ) * (Nat.factorial r0 : ℝ) ≤ (n : ℝ) ^ r0 := by
      exact_mod_cast (by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n r0)
    have hfac_pos : (0 : ℝ) < (Nat.factorial r0 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r0)
    have hch_div : (Nat.choose n r0 : ℝ) ≤ (n : ℝ) ^ r0 / (Nat.factorial r0 : ℝ) :=
      (le_div_iff₀ hfac_pos).mpr hch
    calc (S_tup.card : ℝ)
      _ ≤ (Nat.choose n r0 : ℝ) * (n : ℝ) ^ ((3 * p - 1) * r0) := by exact_mod_cast hcard_nat
      _ ≤ ((n : ℝ) ^ r0 / (Nat.factorial r0 : ℝ)) * (n : ℝ) ^ ((3 * p - 1) * r0) :=
          mul_le_mul_of_nonneg_right hch_div (by positivity)
      _ = (n : ℝ) ^ (3 * p * r0) / (Nat.factorial r0 : ℝ) := by
          rw [div_mul_eq_mul_div, ← pow_add]
          congr 2
          have : r0 + (3 * p - 1) * r0 = 3 * p * r0 := by
            have : 1 + (3 * p - 1) = 3 * p := by omega
            calc r0 + (3 * p - 1) * r0 = (1 + (3 * p - 1)) * r0 := by ring
              _ = 3 * p * r0 := by rw [this]
          exact this
  calc (SimpleGraph.binomialRandom (Fin n) pr).real {G | HasDisjointExtsH2 hp G X r0}
    _ ≤ ∑ zs ∈ S_tup, (SimpleGraph.binomialRandom (Fin n) pr).real
          {G | ∀ e ∈ Finset.univ.biUnion (fun i => extEdgesH2 hp X (zs i)), e ∈ G.edgeFinset} := hmono_m
    _ = ∑ _zs ∈ S_tup, ((n : ℝ) ^ (3 * p * r0))⁻¹ := Finset.sum_congr rfl hterm
    _ = (S_tup.card : ℝ) * ((n : ℝ) ^ (3 * p * r0))⁻¹ := by simp
    _ ≤ ((n : ℝ) ^ (3 * p * r0) / (Nat.factorial r0 : ℝ)) * ((n : ℝ) ^ (3 * p * r0))⁻¹ :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 1 / (Nat.factorial r0 : ℝ) := by
        have hpos : (n : ℝ) ^ (3 * p * r0) ≠ 0 := by positivity
        field_simp [hpos]

/-- Inductive overlapping chain of `m` valid extensions starting from covered set `U`. -/
def OverlapChainH2 {p q n : ℕ} (hp : 2 ≤ p) (G : SimpleGraph (Fin n))
    (X : Fin (3 * (q - p)) → Fin n) : Finset (Fin n) → ℕ → Prop
  | _, 0 => True
  | U, m + 1 =>
    ∃ w : Fin (3 * p) → Fin n,
      IsValidExtH2 hp G X w ∧
      w ⟨0, by omega⟩ ∉ U ∧
      (∃ a : Fin (3 * p), w a ∈ U) ∧
      OverlapChainH2 hp G X (U ∪ Finset.univ.image w) m

lemma prob_overlapChainH2_le {p q n : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hn : 1 ≤ n)
    (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-(p : ℝ) / (q : ℝ)))
    (X : Fin (3 * (q - p)) → Fin n) (hX : Function.Injective X) :
    ∀ (m : ℕ) (U : Finset (Fin n)) (E0 : Finset (Sym2 (Fin n))) (M_U : ℕ),
      1 ≤ M_U → U.card ≤ M_U →
      E0 ⊆ allEdges n →
      (∀ e ∈ E0, ∀ v ∈ e, v ∈ U ∨ ∃ t, v = X t) →
      (SimpleGraph.binomialRandom (Fin n) pr).real
        {G | (∀ e ∈ E0, e ∈ G.edgeFinset) ∧ OverlapChainH2 hp G X U m} ≤
      (pr : ℝ) ^ E0.card *
        ((2 * (M_U + 3 * p * m : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) ^ m := by
  intro m
  induction m with
  | zero =>
    intro U E0 M_U _ _ hE0_sub _
    simp only [OverlapChainH2, and_true, pow_zero, mul_one]
    exact (binomialRandom_real_forall_edges pr E0 hE0_sub).le
  | succ m ih =>
    intro U E0 M_U hMU_pos hU_le hE0_sub hE0_end
    have hpr_nn : (0 : ℝ) ≤ (pr : ℝ) := unitInterval.nonneg pr
    set P := 3 * p
    set Q := 3 * q
    set W_cand : Finset (Fin P → Fin n) :=
      Finset.univ.filter (fun w =>
        Function.Injective w ∧
        (∀ j t, w j ≠ X t) ∧
        w ⟨0, by omega⟩ ∉ U ∧
        (∃ a : Fin P, w a ∈ U))
    have hsub : {G : SimpleGraph (Fin n) |
          (∀ e ∈ E0, e ∈ G.edgeFinset) ∧ OverlapChainH2 hp G X U (m + 1)} ⊆
        ⋃ w ∈ W_cand,
          {G | (∀ e ∈ E0 ∪ extEdgesH2 hp X w, e ∈ G.edgeFinset) ∧
            OverlapChainH2 hp G X (U ∪ Finset.univ.image w) m} := by
      intro G ⟨hG0, w, hval, hw0, hwa, hchain⟩
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval.1, hval.2.1, hw0, hwa⟩) ?_
      refine ⟨?_, hchain⟩
      intro e he
      rw [Finset.mem_union] at he
      rcases he with h1 | h2
      · exact hG0 e h1
      · exact extEdgesH2_subset_edgeFinset_of_valid hp hval e h2
    have hmono := binomialRandom_real_mono_biUnion pr W_cand _ _ hsub
    -- Apply IH to each `w ∈ W_cand`
    set F_step : ℝ := (2 * ((M_U : ℝ) + (3 * p : ℝ) * ((m + 1 : ℕ) : ℝ))) ^ P *
      (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))
    have hterm : ∀ w ∈ W_cand,
        (SimpleGraph.binomialRandom (Fin n) pr).real
          {G | (∀ e ∈ E0 ∪ extEdgesH2 hp X w, e ∈ G.edgeFinset) ∧
            OverlapChainH2 hp G X (U ∪ Finset.univ.image w) m} ≤
        (pr : ℝ) ^ (E0 ∪ extEdgesH2 hp X w).card * F_step ^ m := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hinj, hdisj, _, _⟩
      have hU1_le : (U ∪ Finset.univ.image w).card ≤ M_U + P := by
        calc (U ∪ Finset.univ.image w).card
          _ ≤ U.card + (Finset.univ.image w).card := Finset.card_union_le _ _
          _ ≤ M_U + P := Nat.add_le_add hU_le (Finset.card_image_le.trans (by simp [P]))
      have hE1_sub : E0 ∪ extEdgesH2 hp X w ⊆ allEdges n :=
        Finset.union_subset hE0_sub (extEdgesH2_subset_allEdges hp hinj hdisj)
      have hE1_end : ∀ e ∈ E0 ∪ extEdgesH2 hp X w, ∀ v ∈ e,
          v ∈ U ∪ Finset.univ.image w ∨ ∃ t, v = X t := by
        intro e he v hv
        rw [Finset.mem_union] at he
        rcases he with h1 | h2
        · rcases hE0_end e h1 v hv with hU | hX'
          · exact Or.inl (Finset.mem_union_left _ hU)
          · exact Or.inr hX'
        · rw [extEdgesH2, Finset.mem_union] at h2
          rcases h2 with hc | hr
          · rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
            rw [Sym2.mem_iff] at hv
            rcases hv with rfl | rfl
            · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem w (Finset.mem_univ _)))
            · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem w (Finset.mem_univ _)))
          · rcases Finset.mem_image.mp hr with ⟨t, _, rfl⟩
            rw [Sym2.mem_iff] at hv
            rcases hv with rfl | rfl
            · exact Or.inr ⟨t, rfl⟩
            · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem w (Finset.mem_univ _)))
      have hih := ih (U ∪ Finset.univ.image w) (E0 ∪ extEdgesH2 hp X w) (M_U + P)
        (by omega) hU1_le hE1_sub hE1_end
      have heq_M : ((M_U + P : ℕ) : ℝ) + (3 * p : ℝ) * (m : ℝ) =
          (M_U : ℝ) + (3 * p : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        simp only [P]; push_cast; ring
      simpa only [F_step, P, heq_M] using hih
    -- Group `w ∈ W_cand` by `S_in = {j : Fin P | w j ∈ U}`
    let properNonempty : Finset (Finset (Fin P)) :=
      Finset.univ.filter (fun S => S.Nonempty ∧ S ≠ Finset.univ)
    have hsum_group :
        ∑ w ∈ W_cand, (pr : ℝ) ^ (E0 ∪ extEdgesH2 hp X w).card ≤
        (pr : ℝ) ^ E0.card * F_step := by
      have hpart : W_cand ⊆ properNonempty.biUnion (fun S =>
          W_cand.filter (fun w => Finset.univ.filter (fun j => w j ∈ U) = S)) := by
        intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨_, _, hw0, a, hwa⟩
        refine Finset.mem_biUnion.mpr ⟨Finset.univ.filter (fun j => w j ∈ U), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa⟩⟩, ?_⟩
          intro hall
          have h0 : ⟨0, by omega⟩ ∈ Finset.univ.filter (fun j : Fin P => w j ∈ U) := by
            rw [hall]; exact Finset.mem_univ _
          exact hw0 (Finset.mem_filter.mp h0).2
        · exact Finset.mem_filter.mpr ⟨hw, rfl⟩
      have hdisj_fib : Set.PairwiseDisjoint (properNonempty : Set (Finset (Fin P)))
          (fun S => W_cand.filter (fun w => Finset.univ.filter (fun j => w j ∈ U) = S)) := by
        intro S1 _ S2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [Finset.mem_filter] at hw1 hw2
        exact hne (hw1.2.symm.trans hw2.2)
      have hstep1 : ∑ w ∈ W_cand, (pr : ℝ) ^ (E0 ∪ extEdgesH2 hp X w).card ≤
          ∑ S ∈ properNonempty,
            ∑ w ∈ W_cand.filter (fun w => Finset.univ.filter (fun j => w j ∈ U) = S),
              (pr : ℝ) ^ (E0 ∪ extEdgesH2 hp X w).card := by
        calc ∑ w ∈ W_cand, (pr : ℝ) ^ (E0 ∪ extEdgesH2 hp X w).card
          _ ≤ ∑ w ∈ properNonempty.biUnion (fun S =>
                W_cand.filter (fun w => Finset.univ.filter (fun j => w j ∈ U) = S)),
                (pr : ℝ) ^ (E0 ∪ extEdgesH2 hp X w).card :=
              Finset.sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ => by positivity)
          _ = ∑ S ∈ properNonempty,
                ∑ w ∈ W_cand.filter (fun w => Finset.univ.filter (fun j => w j ∈ U) = S),
                  (pr : ℝ) ^ (E0 ∪ extEdgesH2 hp X w).card :=
              Finset.sum_biUnion hdisj_fib
      -- Bound each fiber `S ∈ properNonempty`
      have hfiber : ∀ S ∈ properNonempty,
          ∑ w ∈ W_cand.filter (fun w => Finset.univ.filter (fun j => w j ∈ U) = S),
            (pr : ℝ) ^ (E0 ∪ extEdgesH2 hp X w).card ≤
          (pr : ℝ) ^ E0.card * (M_U : ℝ) ^ P * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by
        intro S hS
        rcases (Finset.mem_filter.mp hS).2 with ⟨hSne, hSprop⟩
        set F_S := W_cand.filter (fun w => Finset.univ.filter (fun j => w j ∈ U) = S)
        set e_min := Q - totalEdgesH2 (by omega : 0 < P) Q S
        have hpr_le : ∀ w ∈ F_S,
            (pr : ℝ) ^ (E0 ∪ extEdgesH2 hp X w).card ≤
            (pr : ℝ) ^ E0.card * (pr : ℝ) ^ e_min := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwC, hSw⟩
          rcases (Finset.mem_filter.mp hwC).2 with ⟨hinj, hdisj, _, _⟩
          have hcard_u : (E0 ∪ extEdgesH2 hp X w).card = E0.card + (extEdgesH2 hp X w \ E0).card := by
            rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
          rw [hcard_u, pow_add]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hge := card_sdiff_extEdgesH2_ge hp hpq hX hinj hdisj hE0_end
          rw [hSw] at hge
          exact pow_le_pow_of_le_one (unitInterval.nonneg pr) (unitInterval.le_one pr) hge
        -- Count `F_S.card ≤ U.card ^ S.card * n ^ (P - S.card)`
        have hF_card : (F_S.card : ℝ) ≤ (M_U : ℝ) ^ P * (n : ℝ) ^ (P - S.card) := by
          let Dom1 := S → U
          let Dom2 := (Finset.univ \ S : Finset (Fin P)) → Fin n
          let psi : (Fin P → Fin n) → (Fin P → Fin n) := id
          -- Map `w ∈ F_S` injectively into `(S → U) × ((univ \ S) → Fin n)`
          have hcard_nat : F_S.card ≤ U.card ^ S.card * n ^ (P - S.card) := by
            let splitFn (w : Fin P → Fin n) (hw : w ∈ F_S) :
                ({j : Fin P // j ∈ S} → {v : Fin n // v ∈ U}) ×
                ({j : Fin P // j ∉ S} → Fin n) :=
              (fun j => ⟨w j.1, by
                have hSw := (Finset.mem_filter.mp hw).2
                have hj : j.1 ∈ Finset.univ.filter (fun j => w j ∈ U) := by rw [hSw]; exact j.2
                exact (Finset.mem_filter.mp hj).2⟩,
               fun j => w j.1)
            have hcard_sub : F_S.card ≤
                Fintype.card (({j : Fin P // j ∈ S} → {v : Fin n // v ∈ U}) ×
                  ({j : Fin P // j ∉ S} → Fin n)) := by
              rw [← Finset.card_attach]
              refine Finset.card_le_card_of_injOn (fun x => splitFn x.1 x.2)
                (fun _ _ => Finset.mem_univ _) ?_
              intro x1 _ x2 _ heq
              apply Subtype.ext
              funext j
              by_cases hj : j ∈ S
              · have h1 := congrArg Prod.fst heq
                exact congrArg Subtype.val (congrFun h1 ⟨j, hj⟩)
              · have h2 := congrArg Prod.snd heq
                exact congrFun h2 ⟨j, hj⟩
            have hcard_rhs :
                Fintype.card (({j : Fin P // j ∈ S} → {v : Fin n // v ∈ U}) ×
                  ({j : Fin P // j ∉ S} → Fin n)) =
                U.card ^ S.card * n ^ (P - S.card) := by
              simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
              congr 2
              have hnot : Fintype.card {j : Fin P // j ∉ S} = (Finset.univ \ S).card := by
                rw [← Fintype.card_coe]
                refine Fintype.card_congr ?_
                exact
                  { toFun := fun ⟨j, hj⟩ => ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩
                    invFun := fun ⟨j, hj⟩ => ⟨j, (Finset.mem_sdiff.mp hj).2⟩
                    left_inv := fun ⟨_, _⟩ => rfl
                    right_inv := fun ⟨_, _⟩ => rfl }
              rw [hnot, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            omega
          have hS_le_P : S.card ≤ P := by simpa using Finset.card_le_univ S
          have hMU1 : (1 : ℝ) ≤ (M_U : ℝ) := by exact_mod_cast hMU_pos
          calc (F_S.card : ℝ)
            _ ≤ (U.card : ℝ) ^ S.card * (n : ℝ) ^ (P - S.card) := by exact_mod_cast hcard_nat
            _ ≤ (M_U : ℝ) ^ S.card * (n : ℝ) ^ (P - S.card) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hU_le) _) (by positivity)
            _ ≤ (M_U : ℝ) ^ P * (n : ℝ) ^ (P - S.card) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hMU1 hS_le_P) (by positivity)
        have how := overlap_weight_le hp hpq hn pr hpr S hSne hSprop (e_new := e_min) le_rfl
        calc ∑ w ∈ F_S, (pr : ℝ) ^ (E0 ∪ extEdgesH2 hp X w).card
          _ ≤ ∑ _w ∈ F_S, ((pr : ℝ) ^ E0.card * (pr : ℝ) ^ e_min) := Finset.sum_le_sum hpr_le
          _ = (F_S.card : ℝ) * ((pr : ℝ) ^ E0.card * (pr : ℝ) ^ e_min) := by simp
          _ ≤ ((M_U : ℝ) ^ P * (n : ℝ) ^ (P - S.card)) * ((pr : ℝ) ^ E0.card * (pr : ℝ) ^ e_min) :=
              mul_le_mul_of_nonneg_right hF_card (by positivity)
          _ = (pr : ℝ) ^ E0.card * (M_U : ℝ) ^ P * ((n : ℝ) ^ (P - S.card) * (pr : ℝ) ^ e_min) := by ring
          _ ≤ (pr : ℝ) ^ E0.card * (M_U : ℝ) ^ P * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) :=
              mul_le_mul_of_nonneg_left how (by positivity)
      have hcard_pn : (properNonempty.card : ℝ) ≤ (2 : ℝ) ^ P := by
        have h1 : properNonempty.card ≤ (Finset.univ : Finset (Finset (Fin P))).card :=
          Finset.card_le_card (Finset.subset_univ _)
        have h2 : (Finset.univ : Finset (Finset (Fin P))).card = 2 ^ P := by
          simp [Fintype.card_finset, Fintype.card_fin]
        exact_mod_cast (h1.trans_eq h2)
      have hMU_le : (M_U : ℝ) ≤ (M_U : ℝ) + (3 * p : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ (3 * p : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
        linarith only [this]
      calc ∑ w ∈ W_cand, (pr : ℝ) ^ (E0 ∪ extEdgesH2 hp X w).card
        _ ≤ ∑ _S ∈ properNonempty,
              ((pr : ℝ) ^ E0.card * (M_U : ℝ) ^ P * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) :=
            hstep1.trans (Finset.sum_le_sum hfiber)
        _ = (properNonempty.card : ℝ) *
              ((pr : ℝ) ^ E0.card * (M_U : ℝ) ^ P * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) := by simp
        _ ≤ (2 : ℝ) ^ P * ((pr : ℝ) ^ E0.card * (M_U : ℝ) ^ P * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_pn (by positivity)
        _ = (pr : ℝ) ^ E0.card * ((2 * (M_U : ℝ)) ^ P * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) := by
            rw [mul_pow]; ring
        _ ≤ (pr : ℝ) ^ E0.card * F_step := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact pow_le_pow_left₀ (by positivity) (by linarith only [hMU_le]) P
    calc (SimpleGraph.binomialRandom (Fin n) pr).real
          {G | (∀ e ∈ E0, e ∈ G.edgeFinset) ∧ OverlapChainH2 hp G X U (m + 1)}
      _ ≤ ∑ w ∈ W_cand, (SimpleGraph.binomialRandom (Fin n) pr).real
            {G | (∀ e ∈ E0 ∪ extEdgesH2 hp X w, e ∈ G.edgeFinset) ∧
              OverlapChainH2 hp G X (U ∪ Finset.univ.image w) m} := hmono
      _ ≤ ∑ w ∈ W_cand, ((pr : ℝ) ^ (E0 ∪ extEdgesH2 hp X w).card * F_step ^ m) :=
          Finset.sum_le_sum hterm
      _ = (∑ w ∈ W_cand, (pr : ℝ) ^ (E0 ∪ extEdgesH2 hp X w).card) * F_step ^ m :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((pr : ℝ) ^ E0.card * F_step) * F_step ^ m :=
          mul_le_mul_of_nonneg_right hsum_group (by positivity)
      _ = (pr : ℝ) ^ E0.card * F_step ^ (m + 1) := by rw [pow_succ']; ring
      _ = (pr : ℝ) ^ E0.card *
            ((2 * (M_U + 3 * p * (m + 1 : ℕ) : ℝ)) ^ (3 * p) *
              (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) ^ (m + 1) := by
          simp only [F_step, P]

/-! ## Part 4: Deterministic 2-Phase Greedy Extraction & Main `UPPER` Bound -/

/-- Event that a fixed injective `X` has `1 ≤ r < r0` pairwise disjoint extensions
followed by an overlapping chain of length `t`. -/
def HasDisjointThenOverlapH2 {p q n : ℕ} (hp : 2 ≤ p) (G : SimpleGraph (Fin n))
    (X : Fin (3 * (q - p)) → Fin n) (r t : ℕ) : Prop :=
  ∃ zs : Fin r → Fin (3 * p) → Fin n,
    (∀ i, IsValidExtH2 hp G X (zs i)) ∧
    (∀ i1 i2, i1 ≠ i2 → ∀ j1 j2, zs i1 j1 ≠ zs i2 j2) ∧
    OverlapChainH2 hp G X (Finset.univ.biUnion (fun i => Finset.univ.image (zs i))) t

lemma prob_hasDisjointThenOverlapH2_le {p q n r t : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hn : 1 ≤ n)
    (hr : 1 ≤ r) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-(p : ℝ) / (q : ℝ)))
    (X : Fin (3 * (q - p)) → Fin n) (hX : Function.Injective X) :
    (SimpleGraph.binomialRandom (Fin n) pr).real {G | HasDisjointThenOverlapH2 hp G X r t} ≤
      ((2 * (3 * p * (r + t) : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) ^ t := by
  set P := 3 * p
  set Q := 3 * q
  let S_tup : Finset (Fin r → Fin P → Fin n) :=
    Finset.univ.filter (fun zs =>
      (∀ i, Function.Injective (zs i)) ∧
      (∀ i j t', zs i j ≠ X t') ∧
      (∀ i1 i2, i1 ≠ i2 → ∀ j1 j2, zs i1 j1 ≠ zs i2 j2))
  have hsub : {G : SimpleGraph (Fin n) | HasDisjointThenOverlapH2 hp G X r t} ⊆
      ⋃ zs ∈ S_tup,
        {G | (∀ e ∈ Finset.univ.biUnion (fun i => extEdgesH2 hp X (zs i)), e ∈ G.edgeFinset) ∧
          OverlapChainH2 hp G X (Finset.univ.biUnion (fun i => Finset.univ.image (zs i))) t} := by
    intro G ⟨zs, hval, hdisj, hchain⟩
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (hval i).1,
      fun i j t' => (hval i).2.1 j t', hdisj⟩) ⟨?_, hchain⟩
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
    exact extEdgesH2_subset_edgeFinset_of_valid hp (hval i) e hei
  have hmono := binomialRandom_real_mono_biUnion pr S_tup _ _ hsub
  set F : ℝ := ((2 * (3 * p * (r + t) : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) ^ t
  have hterm : ∀ zs ∈ S_tup,
      (SimpleGraph.binomialRandom (Fin n) pr).real
        {G | (∀ e ∈ Finset.univ.biUnion (fun i => extEdgesH2 hp X (zs i)), e ∈ G.edgeFinset) ∧
          OverlapChainH2 hp G X (Finset.univ.biUnion (fun i => Finset.univ.image (zs i))) t} ≤
      ((n : ℝ) ^ (P * r))⁻¹ * F := by
    intro zs hzs
    rcases (Finset.mem_filter.mp hzs).2 with ⟨hinj, hdisjX, hdisjZ⟩
    let U0 := Finset.univ.biUnion (fun i : Fin r => Finset.univ.image (zs i))
    let E0 := Finset.univ.biUnion (fun i : Fin r => extEdgesH2 hp X (zs i))
    have hU0_le : U0.card ≤ P * r := by
      calc U0.card ≤ ∑ i : Fin r, (Finset.univ.image (zs i)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin r, P := Finset.sum_le_sum (fun i _ => Finset.card_image_le.trans (by simp [P]))
        _ = P * r := by simp [mul_comm]
    have hE0_sub : E0 ⊆ allEdges n := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
      exact extEdgesH2_subset_allEdges hp (hinj i) (hdisjX i) hei
    have hE0_end : ∀ e ∈ E0, ∀ v ∈ e, v ∈ U0 ∨ ∃ t', v = X t' := by
      intro e he v hv
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
      rw [extEdgesH2, Finset.mem_union] at hei
      rcases hei with hc | hr'
      · rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact Or.inl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
        · exact Or.inl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
      · rcases Finset.mem_image.mp hr' with ⟨t', _, rfl⟩
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact Or.inr ⟨t', rfl⟩
        · exact Or.inl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    have hE0_card : E0.card = r * Q := by
      rw [Finset.card_biUnion]
      · simp_rw [card_extEdgesH2 hp hpq hX (hinj _) (hdisjX _)]
        simp [Q]
      · intro i1 _ i2 _ hne
        exact disjoint_extEdgesH2_of_disjoint_range hp (hdisjX i1) (hdisjX i2) (hdisjZ i1 i2 hne)
    have hpr_E0 : (pr : ℝ) ^ E0.card = ((n : ℝ) ^ (P * r))⁻¹ := by
      rw [hE0_card, hpr]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (n : ℝ) (P * r), ← Real.rpow_neg hn_pos.le]
      congr 1; simp only [P, Q]; push_cast; field_simp [hq_pos.ne']
    have hPr_pos : 1 ≤ P * r := Nat.mul_pos (by omega) hr
    have hchain := prob_overlapChainH2_le hp hpq hn pr hpr X hX t U0 E0 (P * r)
      hPr_pos hU0_le hE0_sub hE0_end
    rw [hpr_E0] at hchain
    have heq_M : ((P * r : ℕ) : ℝ) + (3 * p : ℝ) * (t : ℝ) = (3 * p * (r + t) : ℝ) := by
      simp only [P]; push_cast; ring
    simpa only [F, heq_M] using hchain
  have hcard_S : (S_tup.card : ℝ) ≤ (n : ℝ) ^ (P * r) := by
    have h1 : S_tup.card ≤ Fintype.card (Fin r → Fin P → Fin n) := Finset.card_le_univ _
    have h2 : Fintype.card (Fin r → Fin P → Fin n) = n ^ (P * r) := by
      simp [Fintype.card_fin, ← pow_mul]
    exact_mod_cast (h1.trans_eq h2)
  calc (SimpleGraph.binomialRandom (Fin n) pr).real {G | HasDisjointThenOverlapH2 hp G X r t}
    _ ≤ ∑ zs ∈ S_tup, (((n : ℝ) ^ (P * r))⁻¹ * F) := hmono.trans (Finset.sum_le_sum hterm)
    _ = (S_tup.card : ℝ) * (((n : ℝ) ^ (P * r))⁻¹ * F) := by simp
    _ ≤ (n : ℝ) ^ (P * r) * (((n : ℝ) ^ (P * r))⁻¹ * F) :=
        mul_le_mul_of_nonneg_right hcard_S (by positivity)
    _ = F := by
        have hpos : (n : ℝ) ^ (P * r) ≠ 0 := by positivity
        field_simp [hpos]

/-- Deterministic 2-phase extraction: if `|nbhdSetH2 hp G X| > K_max`
with `3 * p * (r0 + t) ≤ K_max` and `1 ≤ r0`, then `X` is injective and either
`HasDisjointExtsH2 hp G X r0` or `∃ r, 1 ≤ r ∧ r < r0 ∧ HasDisjointThenOverlapH2 hp G X r t`. -/
lemma greedy_extract_h2 {p q n K_max r0 t : ℕ} (hp : 2 ≤ p)
    (hr0 : 1 ≤ r0) (hK : 3 * p * (r0 + t) ≤ K_max)
    (G : SimpleGraph (Fin n)) (X : Fin (3 * (q - p)) → Fin n)
    (hbig : K_max < (nbhdSetH2 hp G X).card) :
    Function.Injective X ∧
    (HasDisjointExtsH2 hp G X r0 ∨
      ∃ r : ℕ, 1 ≤ r ∧ r < r0 ∧ HasDisjointThenOverlapH2 hp G X r t) := by
  set P := 3 * p
  set Nset := nbhdSetH2 hp G X
  have hN_ne : Nset.Nonempty := Finset.card_pos.mp (by omega)
  have hX_inj : Function.Injective X := by
    rcases hN_ne with ⟨v0, hv0⟩
    dsimp only [Nset, nbhdSetH2] at hv0
    rw [Finset.mem_filter] at hv0
    exact ((evalNbhd_nbhdPredH2 hp G X v0).mp hv0.2).1
  refine ⟨hX_inj, ?_⟩
  -- For each `v ∈ Nset`, choose a canonical valid extension `extOf v` with `extOf v 0 = v`.
  have hex_v : ∀ v ∈ Nset, ∃ z : Fin P → Fin n, z ⟨0, by omega⟩ = v ∧ IsValidExtH2 hp G X z := by
    intro v hv
    dsimp only [Nset, nbhdSetH2] at hv
    rw [Finset.mem_filter] at hv
    rcases ((evalNbhd_nbhdPredH2 hp G X v).mp hv.2).2 with ⟨z, hz0, hinj, hdisj, hcyc, hroot⟩
    exact ⟨z, hz0, hinj, hdisj, hcyc, hroot⟩
  -- Consider all `r ≤ r0` admitting `r` pairwise vertex-disjoint extensions from `Nset`.
  let GoodR (r : ℕ) : Prop :=
    ∃ zs : Fin r → Fin P → Fin n,
      (∀ i, IsValidExtH2 hp G X (zs i)) ∧
      (∀ i1 i2, i1 ≠ i2 → ∀ j1 j2, zs i1 j1 ≠ zs i2 j2)
  have hGood1 : GoodR 1 := by
    rcases hN_ne with ⟨v0, hv0⟩
    rcases hex_v v0 hv0 with ⟨z, _, hval⟩
    exact ⟨fun _ => z, fun _ => hval, fun i1 i2 hne => absurd (Subsingleton.elim i1 i2) hne⟩
  let Rset : Finset ℕ := (Finset.range (r0 + 1)).filter GoodR
  have hR_ne : Rset.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hGood1⟩⟩
  generalize hr_def : Rset.max' hR_ne = r
  have hr_mem : r ∈ Rset := hr_def ▸ Finset.max'_mem Rset hR_ne
  have hr_le : r ≤ r0 := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1; omega
  have hr_ge1 : 1 ≤ r := hr_def ▸ Finset.le_max' Rset 1
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hGood1⟩)
  rcases (Finset.mem_filter.mp hr_mem).2 with ⟨zs, hval, hdisj⟩
  by_cases hreq : r = r0
  · left
    subst hreq
    -- Sort `zs` so that `zs i 0` is strictly increasing!
    let V0 : Finset (Fin n) := Finset.univ.image (fun i : Fin r => zs i ⟨0, by omega⟩)
    have hinj0 : Function.Injective (fun i : Fin r => zs i ⟨0, by omega⟩) := by
      intro i1 i2 heq
      by_contra hne
      exact hdisj i1 i2 hne ⟨0, by omega⟩ ⟨0, by omega⟩ heq
    have hV0_card : V0.card = r := by
      rw [Finset.card_image_of_injective _ hinj0]; simp
    let emb : Fin r ↪o Fin n := V0.orderEmbOfFin hV0_card
    -- For each `k : Fin r`, `emb k ∈ V0`, so pick its unique index `perm k : Fin r`
    have hperm_ex : ∀ k : Fin r, ∃ i : Fin r, zs i ⟨0, by omega⟩ = emb k := by
      intro k
      have hm : emb k ∈ V0 := Finset.orderEmbOfFin_mem V0 hV0_card k
      rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    let perm : Fin r → Fin r := fun k => Classical.choose (hperm_ex k)
    have hperm_spec : ∀ k : Fin r, zs (perm k) ⟨0, by omega⟩ = emb k :=
      fun k => Classical.choose_spec (hperm_ex k)
    have hperm_inj : Function.Injective perm := by
      intro k1 k2 heq
      apply emb.injective
      rw [← hperm_spec k1, ← hperm_spec k2, heq]
    refine ⟨fun k => zs (perm k), ?_, fun k => hval (perm k), ?_⟩
    · intro k1 k2 hlt
      dsimp only
      rw [hperm_spec k1, hperm_spec k2]
      exact emb.strictMono hlt
    · intro k1 k2 hne j1 j2
      exact hdisj (perm k1) (perm k2) (fun h => hne (hperm_inj h)) j1 j2
  · right
    have hr_lt : r < r0 := by omega
    refine ⟨r, hr_ge1, hr_lt, zs, hval, hdisj, ?_⟩
    -- Maximality of `r`: EVERY valid extension `w` overlaps `U0 = ⋃ i, range (zs i)`!
    let U0 := Finset.univ.biUnion (fun i : Fin r => Finset.univ.image (zs i))
    have hmax_ov : ∀ w : Fin P → Fin n, IsValidExtH2 hp G X w → ∃ a : Fin P, w a ∈ U0 := by
      intro w hw
      by_contra hno
      push Not at hno
      have hGood_succ : GoodR (r + 1) := by
        let zs' : Fin (r + 1) → Fin P → Fin n := fun i =>
          if h : i.val < r then zs ⟨i.val, h⟩ else w
        refine ⟨zs', ?_, ?_⟩
        · intro i
          dsimp only [zs']
          split_ifs with h
          · exact hval ⟨i.val, h⟩
          · exact hw
        · intro i1 i2 hne j1 j2
          dsimp only [zs']
          by_cases h1 : i1.val < r <;> by_cases h2 : i2.val < r <;> simp only [h1, h2, ↓reduceDIte]
          · exact hdisj ⟨i1.val, h1⟩ ⟨i2.val, h2⟩
              (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) j1 j2
          · intro heq
            exact hno j2 (Finset.mem_biUnion.mpr ⟨⟨i1.val, h1⟩, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨j1, Finset.mem_univ _, heq⟩⟩)
          · intro heq
            exact hno j1 (Finset.mem_biUnion.mpr ⟨⟨i2.val, h2⟩, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨j2, Finset.mem_univ _, heq.symm⟩⟩)
          · exact absurd (Fin.ext (by omega : i1.val = i2.val)) hne
      have hmem_succ : r + 1 ∈ Rset :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hGood_succ⟩
      have hle_succ : r + 1 ≤ r := hr_def ▸ Finset.le_max' Rset (r + 1) hmem_succ
      omega
    -- Now build `OverlapChainH2 hp G X U m` for any `m ≤ t` and any `U ⊇ U0` with `U.card + P * m ≤ K_max`!
    have hU0_card : U0.card ≤ P * r := by
      calc U0.card ≤ ∑ i : Fin r, (Finset.univ.image (zs i)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin r, P := Finset.sum_le_sum (fun i _ => Finset.card_image_le.trans (by simp [P]))
        _ = P * r := by simp [mul_comm]
    have hbuild : ∀ (m : ℕ) (U : Finset (Fin n)), U0 ⊆ U → U.card + P * m ≤ K_max →
        OverlapChainH2 hp G X U m := by
      intro m
      induction m with
      | zero => intro _ _ _; trivial
      | succ m ih =>
        intro U hU0_sub hU_card
        have hlt_N : U.card < Nset.card := by omega
        have hdiff_ne : (Nset \ U).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub_U : Nset ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have := Finset.card_le_card hsub_U
          omega
        rcases hdiff_ne with ⟨v, hv⟩
        rcases Finset.mem_sdiff.mp hv with ⟨hvN, hvU⟩
        rcases hex_v v hvN with ⟨w, hw0, hw_val⟩
        rcases hmax_ov w hw_val with ⟨a, ha⟩
        refine ⟨w, hw_val, hw0.symm ▸ hvU, ⟨a, hU0_sub ha⟩, ?_⟩
        refine ih (U ∪ Finset.univ.image w) (hU0_sub.trans Finset.subset_union_left) ?_
        have h1 : (U ∪ Finset.univ.image w).card ≤ U.card + P := by
          calc (U ∪ Finset.univ.image w).card
            _ ≤ U.card + (Finset.univ.image w).card := Finset.card_union_le _ _
            _ ≤ U.card + P := Nat.add_le_add_left (Finset.card_image_le.trans (by simp [P])) _
        have : P * (m + 1) = P + P * m := by ring
        omega
    refine hbuild t U0 (Finset.Subset.refl _) ?_
    have : P * r + P * t ≤ P * (r0 + t) := by
      have : r + t ≤ r0 + t := by omega
      calc P * r + P * t = P * (r + t) := by ring
        _ ≤ P * (r0 + t) := Nat.mul_le_mul_left P this
    omega

/-- Main `UPPER` probability bound for `nbhdPredH2`. -/
theorem prob_upper_fail_h2_le {p q n K_max r0 t : ℕ}
    (hp : 2 ≤ p) (hpq : p < q) (hn : 1 ≤ n)
    (hr0 : 1 ≤ r0) (hK : 3 * p * (r0 + t) ≤ K_max)
    (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-(p : ℝ) / (q : ℝ))) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G | ∃ X : Fin (3 * (q - p)) → Fin n,
        K_max < (nbhdSetH2 hp G X).card} ≤
    (n : ℝ) ^ (3 * (q - p)) / (Nat.factorial r0 : ℝ) +
    (n : ℝ) ^ (3 * (q - p)) * (r0 : ℝ) *
      ((2 * (3 * p * (r0 + t) : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) ^ t := by
  set kn := 3 * (q - p)
  set P := 3 * p
  set Q := 3 * q
  let InjX : Finset (Fin kn → Fin n) := Finset.univ.filter Function.Injective
  have hsub : {G : SimpleGraph (Fin n) | ∃ X : Fin kn → Fin n,
        K_max < (nbhdSetH2 hp G X).card} ⊆
      ⋃ X ∈ InjX, {G | K_max < (nbhdSetH2 hp G X).card} := by
    intro G ⟨X, hbig⟩
    have hX := (greedy_extract_h2 hp hr0 hK G X hbig).1
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩) hbig
  have hmono := binomialRandom_real_mono_biUnion pr InjX _ _ hsub
  set B_X : ℝ := 1 / (Nat.factorial r0 : ℝ) +
    (r0 : ℝ) * ((2 * (3 * p * (r0 + t) : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) ^ t
  have hterm : ∀ X ∈ InjX,
      (SimpleGraph.binomialRandom (Fin n) pr).real
        {G | K_max < (nbhdSetH2 hp G X).card} ≤ B_X := by
    intro X hX_mem
    have hX : Function.Injective X := (Finset.mem_filter.mp hX_mem).2
    have hsplit : {G : SimpleGraph (Fin n) | K_max < (nbhdSetH2 hp G X).card} ⊆
        {G | HasDisjointExtsH2 hp G X r0} ∪
        ⋃ r ∈ Finset.Ico 1 r0, {G | HasDisjointThenOverlapH2 hp G X r t} := by
      intro G hbig
      rcases (greedy_extract_h2 hp hr0 hK G X hbig).2 with hA | ⟨r, hr1, hr2, hB⟩
      · exact Or.inl hA
      · exact Or.inr (Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hr1, hr2⟩) hB)
    have h1 := (measureReal_mono (μ := SimpleGraph.binomialRandom (Fin n) pr) hsplit
      (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    have hA := prob_hasDisjointExtsH2_le hp hpq hn (r0 := r0) pr hpr X hX
    have hB : (SimpleGraph.binomialRandom (Fin n) pr).real
        (⋃ r ∈ Finset.Ico 1 r0, {G | HasDisjointThenOverlapH2 hp G X r t}) ≤
        (r0 : ℝ) * ((2 * (3 * p * (r0 + t) : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) ^ t := by
      have hu := measureReal_biUnion_finset_le (μ := SimpleGraph.binomialRandom (Fin n) pr) (s := Finset.Ico 1 r0)
        (f := fun r => {G | HasDisjointThenOverlapH2 hp G X r t})
      have hle_each : ∀ r ∈ Finset.Ico 1 r0,
          (SimpleGraph.binomialRandom (Fin n) pr).real {G | HasDisjointThenOverlapH2 hp G X r t} ≤
          ((2 * (3 * p * (r0 + t) : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) ^ t := by
        intro r hr
        rcases Finset.mem_Ico.mp hr with ⟨hr1, hr2⟩
        have hb := prob_hasDisjointThenOverlapH2_le hp hpq hn hr1 (t := t) pr hpr X hX
        refine hb.trans ?_
        apply pow_le_pow_left₀ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        have : (r : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hr2.le
        have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by positivity
        nlinarith only [this, hp_nn]
      have hcard_ico : ((Finset.Ico 1 r0).card : ℝ) ≤ (r0 : ℝ) := by
        rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le r0 1
      calc (SimpleGraph.binomialRandom (Fin n) pr).real
            (⋃ r ∈ Finset.Ico 1 r0, {G | HasDisjointThenOverlapH2 hp G X r t})
        _ ≤ ∑ _r ∈ Finset.Ico 1 r0,
              ((2 * (3 * p * (r0 + t) : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) ^ t :=
            hu.trans (Finset.sum_le_sum hle_each)
        _ = ((Finset.Ico 1 r0).card : ℝ) *
              ((2 * (3 * p * (r0 + t) : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) ^ t := by simp
        _ ≤ (r0 : ℝ) * ((2 * (3 * p * (r0 + t) : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) ^ t :=
            mul_le_mul_of_nonneg_right hcard_ico (by positivity)
    linarith only [h1, hA, hB]
  have hcard_X : (InjX.card : ℝ) ≤ (n : ℝ) ^ kn := by
    have h1 : InjX.card ≤ Fintype.card (Fin kn → Fin n) := Finset.card_le_univ _
    have h2 : Fintype.card (Fin kn → Fin n) = n ^ kn := by simp
    exact_mod_cast (h1.trans_eq h2)
  calc (SimpleGraph.binomialRandom (Fin n) pr).real
        {G | ∃ X : Fin kn → Fin n, K_max < (nbhdSetH2 hp G X).card}
    _ ≤ ∑ _X ∈ InjX, B_X := hmono.trans (Finset.sum_le_sum hterm)
    _ = (InjX.card : ℝ) * B_X := by simp
    _ ≤ (n : ℝ) ^ kn * B_X := mul_le_mul_of_nonneg_right hcard_X (by positivity)
    _ = (n : ℝ) ^ (3 * (q - p)) / (Nat.factorial r0 : ℝ) +
        (n : ℝ) ^ (3 * (q - p)) * (r0 : ℝ) *
          ((2 * (3 * p * (r0 + t) : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) ^ t := by
        simp only [B_X, kn]; ring

end ShelahSpencerZeroOneLaw.H2Upper
