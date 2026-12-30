module

public import Mathlib
public import Solution.ProbBounds
public import Solution.LogicTower
public import Solution.H1
public import Solution.H2Balanced
public import Solution.H2Upper

/-!
# Size Lower Bound (`SIZE`) for `H2` (`2 ≤ p < q`)

Proves `prob_size_fail_h2_le`: in `G(n, n^{-p/q})`, the probability that no root tuple
`X : Fin (3 * (q - p)) → Fin n` has `|nbhdSetH2 hp G X| ≥ S0` is at most
  `S0 * (4 * (P! + (64 * P * S0^2)^P) * (8 * S0)^P / n + (2 * P)^P / c_mu * n^{-1/Q}) + exp(-m * p_hit^S0)`,
where `P = 3 * p`, `Q = 3 * q`, `k_n = 3 * (q - p)`, `m = (n - S0 * ((n / 2) / S0)) / k_n`,
`c_mu = (1/2) * (8 * S0)^{-P}`, and `p_hit = c_mu / (P! + 2)`.
-/

@[expose] public section

open FirstOrder Filter MeasureTheory Finset unitInterval
open scoped Classical

namespace ShelahSpencerZeroOneLaw.H2Size

open ShelahSpencerZeroOneLaw.H1
open ShelahSpencerZeroOneLaw.LogicTower
open ShelahSpencerZeroOneLaw.H2Balanced
open ShelahSpencerZeroOneLaw.H2Upper

/-! ## Part 1: Finite Discrete Expectation, Markov, Chebyshev, and Paley–Zygmund -/

/-- Point mass of `G` under `SimpleGraph.binomialRandom (Fin n) pr`. -/
noncomputable def gWeight (n : ℕ) (pr : I) (G : SimpleGraph (Fin n)) : ℝ :=
  (SimpleGraph.binomialRandom (Fin n) pr).real {G}

lemma gWeight_nonneg (n : ℕ) (pr : I) (G : SimpleGraph (Fin n)) : 0 ≤ gWeight n pr G :=
  MeasureTheory.measureReal_nonneg

lemma measureReal_eq_sum_gWeight (n : ℕ) (pr : I) (A : Set (SimpleGraph (Fin n))) :
    (SimpleGraph.binomialRandom (Fin n) pr).real A =
      ∑ G ∈ Finset.univ.filter (fun G => G ∈ A), gWeight n pr G := by
  have hA : A = ⋃ G ∈ Finset.univ.filter (fun G => G ∈ A), ({G} : Set (SimpleGraph (Fin n))) := by
    ext G; simp
  conv_lhs => rw [hA]
  rw [measureReal_biUnion_finset]
  · rfl
  · intro G1 _ G2 _ hne
    change Disjoint ({G1} : Set _) {G2}
    rw [Set.disjoint_singleton]
    exact hne
  · intro G _; exact Prob.measurableSet_of_fin n _

lemma sum_gWeight_eq_one (n : ℕ) (pr : I) :
    ∑ G : SimpleGraph (Fin n), gWeight n pr G = 1 := by
  have h := measureReal_eq_sum_gWeight n pr Set.univ
  simp only [Set.mem_univ, Finset.filter_true] at h
  rw [← h]
  simp [MeasureTheory.measureReal_def]

/-- Finite expectation of `f : SimpleGraph (Fin n) → ℝ`. -/
noncomputable def gExp (n : ℕ) (pr : I) (f : SimpleGraph (Fin n) → ℝ) : ℝ :=
  ∑ G : SimpleGraph (Fin n), gWeight n pr G * f G

lemma gExp_indicator (n : ℕ) (pr : I) (A : Set (SimpleGraph (Fin n))) :
    gExp n pr (fun G => if G ∈ A then (1 : ℝ) else 0) =
      (SimpleGraph.binomialRandom (Fin n) pr).real A := by
  rw [gExp, measureReal_eq_sum_gWeight]
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]

lemma gExp_indicator_pred (n : ℕ) (pr : I) (P : SimpleGraph (Fin n) → Prop) [DecidablePred P] :
    gExp n pr (fun G => if P G then (1 : ℝ) else 0) =
      (SimpleGraph.binomialRandom (Fin n) pr).real {G | P G} := by
  rw [← gExp_indicator n pr {G | P G}]
  refine Finset.sum_congr rfl (fun G _ => ?_)
  by_cases h : P G <;> simp [h]

lemma gExp_sum {ι : Type*} (n : ℕ) (pr : I) (s : Finset ι)
    (f : ι → SimpleGraph (Fin n) → ℝ) :
    gExp n pr (fun G => ∑ i ∈ s, f i G) = ∑ i ∈ s, gExp n pr (f i) := by
  simp only [gExp, Finset.mul_sum]
  exact Finset.sum_comm

lemma gExp_markov (n : ℕ) (pr : I) (f : SimpleGraph (Fin n) → ℝ)
    (hf : ∀ G, 0 ≤ f G) {c : ℝ} (hc : 0 < c) :
    (SimpleGraph.binomialRandom (Fin n) pr).real {G | c ≤ f G} ≤ gExp n pr f / c := by
  rw [le_div_iff₀ hc, measureReal_eq_sum_gWeight, gExp, Finset.sum_mul]
  calc ∑ G ∈ Finset.univ.filter (fun G => G ∈ {G | c ≤ f G}), gWeight n pr G * c
    _ ≤ ∑ G ∈ Finset.univ.filter (fun G => G ∈ {G | c ≤ f G}), gWeight n pr G * f G := by
        apply Finset.sum_le_sum
        intro G hG
        have hle : c ≤ f G := (Finset.mem_filter.mp hG).2
        exact mul_le_mul_of_nonneg_left hle (gWeight_nonneg n pr G)
    _ ≤ ∑ G : SimpleGraph (Fin n), gWeight n pr G * f G :=
        Finset.sum_le_univ_sum_of_nonneg (fun G => mul_nonneg (gWeight_nonneg n pr G) (hf G))

lemma gExp_chebyshev_lower (n : ℕ) (pr : I) (f : SimpleGraph (Fin n) → ℝ)
    {μ : ℝ} (hμ_pos : 0 < μ) (hμ_eq : gExp n pr f = μ) :
    (SimpleGraph.binomialRandom (Fin n) pr).real {G | f G < μ / 2} ≤
      4 * (gExp n pr (fun G => (f G) ^ 2) - μ ^ 2) / μ ^ 2 := by
  have hsq_pos : 0 < (μ / 2) ^ 2 := by positivity
  have hsub : {G : SimpleGraph (Fin n) | f G < μ / 2} ⊆
      {G | (μ / 2) ^ 2 ≤ (f G - μ) ^ 2} := by
    intro G hlt
    change f G < μ / 2 at hlt
    change (μ / 2) ^ 2 ≤ (f G - μ) ^ 2
    have h1 : μ / 2 ≤ μ - f G := by linarith
    have h2 : (μ / 2) ^ 2 ≤ (μ - f G) ^ 2 := sq_le_sq' (by linarith) h1
    linarith
  have h1 : (SimpleGraph.binomialRandom (Fin n) pr).real {G | f G < μ / 2} ≤
      gExp n pr (fun G => (f G - μ) ^ 2) / (μ / 2) ^ 2 :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans
      (gExp_markov n pr (fun G => (f G - μ) ^ 2) (fun _ => sq_nonneg _) hsq_pos)
  have hvar : gExp n pr (fun G => (f G - μ) ^ 2) =
      gExp n pr (fun G => (f G) ^ 2) - μ ^ 2 := by
    have hexp : ∀ G, gWeight n pr G * (f G - μ) ^ 2 =
        gWeight n pr G * (f G) ^ 2 - 2 * μ * (gWeight n pr G * f G) + μ ^ 2 * gWeight n pr G := by
      intro G; ring
    simp only [gExp, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1' : ∑ G : SimpleGraph (Fin n), gWeight n pr G * f G = μ := hμ_eq
    have h2' : ∑ G : SimpleGraph (Fin n), gWeight n pr G = 1 := sum_gWeight_eq_one n pr
    rw [h1', h2']
    ring
  rw [hvar] at h1
  convert h1 using 1
  field_simp [hμ_pos.ne']
  ring

lemma gExp_paley_zygmund (n : ℕ) (pr : I) (f : SimpleGraph (Fin n) → ℝ)
    (hf : ∀ G, 0 ≤ f G) :
    (gExp n pr f) ^ 2 ≤
      (SimpleGraph.binomialRandom (Fin n) pr).real {G | 0 < f G} *
        gExp n pr (fun G => (f G) ^ 2) := by
  let S := Finset.univ.filter (fun G : SimpleGraph (Fin n) => 0 < f G)
  have hEf : gExp n pr f = ∑ G ∈ S, Real.sqrt (gWeight n pr G) * (Real.sqrt (gWeight n pr G) * f G) := by
    rw [gExp]
    have hzero : ∀ G ∈ Finset.univ, G ∉ S → gWeight n pr G * f G = 0 := by
      intro G _ hG
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hG
      have h0 : f G = 0 := le_antisymm hG (hf G)
      simp [h0]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
    refine Finset.sum_congr rfl (fun G _ => ?_)
    rw [← mul_assoc, Real.mul_self_sqrt (gWeight_nonneg n pr G)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun G => Real.sqrt (gWeight n pr G))
    (fun G => Real.sqrt (gWeight n pr G) * f G)
  rw [← hEf] at hcs
  have hA : ∑ G ∈ S, Real.sqrt (gWeight n pr G) ^ 2 =
      (SimpleGraph.binomialRandom (Fin n) pr).real {G | 0 < f G} := by
    rw [measureReal_eq_sum_gWeight]
    refine Finset.sum_congr rfl (fun G _ => Real.sq_sqrt (gWeight_nonneg n pr G))
  have hB : ∑ G ∈ S, (Real.sqrt (gWeight n pr G) * f G) ^ 2 ≤
      gExp n pr (fun G => (f G) ^ 2) := by
    rw [gExp]
    calc ∑ G ∈ S, (Real.sqrt (gWeight n pr G) * f G) ^ 2
      _ = ∑ G ∈ S, gWeight n pr G * (f G) ^ 2 := by
          refine Finset.sum_congr rfl (fun G _ => ?_)
          rw [mul_pow, Real.sq_sqrt (gWeight_nonneg n pr G)]
      _ ≤ ∑ G : SimpleGraph (Fin n), gWeight n pr G * (f G) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun G => mul_nonneg (gWeight_nonneg n pr G) (sq_nonneg _))
  rw [hA] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hB MeasureTheory.measureReal_nonneg)

/-! ## Part 2: Vertex Partition and Disjoint Edge Supports -/

/-- Sub-pool `W_a` of size `n1 = (n / 2) / S0` (`a : Fin S0`). -/
def poolW (n S0 : ℕ) (a : Fin S0) : Finset (Fin n) :=
  let n1 := (n / 2) / S0
  (Finset.range n1).attach.image (fun j =>
    ⟨a.val * n1 + j.1, by
      have hj : j.1 < n1 := Finset.mem_range.mp j.2
      have h1 : a.val * n1 + n1 = (a.val + 1) * n1 := by ring
      have h2 : (a.val + 1) * n1 ≤ S0 * n1 := Nat.mul_le_mul_right n1 a.isLt
      have h3 : S0 * n1 ≤ n / 2 := Nat.mul_div_le (n / 2) S0
      omega⟩)

lemma mem_poolW_lt {n S0 : ℕ} {a : Fin S0} {v : Fin n} (hv : v ∈ poolW n S0 a) :
    v.val < S0 * ((n / 2) / S0) := by
  rcases Finset.mem_image.mp hv with ⟨⟨j, hj⟩, _, rfl⟩
  have hjlt : j < (n / 2) / S0 := Finset.mem_range.mp hj
  have h1 : a.val * ((n / 2) / S0) + ((n / 2) / S0) = (a.val + 1) * ((n / 2) / S0) := by ring
  have h2 : (a.val + 1) * ((n / 2) / S0) ≤ S0 * ((n / 2) / S0) :=
    Nat.mul_le_mul_right _ a.isLt
  nlinarith

lemma card_poolW (n S0 : ℕ) (a : Fin S0) : (poolW n S0 a).card = (n / 2) / S0 := by
  dsimp only [poolW]
  rw [Finset.card_image_of_injective]
  · simp
  · intro ⟨j1, _⟩ ⟨j2, _⟩ h
    have hv : a.val * ((n / 2) / S0) + j1 = a.val * ((n / 2) / S0) + j2 := congrArg Fin.val h
    exact Subtype.ext (Nat.add_left_cancel hv)

lemma disjoint_poolW {n S0 : ℕ} {a1 a2 : Fin S0} (hne : a1 ≠ a2) :
    Disjoint (poolW n S0 a1) (poolW n S0 a2) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  rcases Finset.mem_image.mp h1 with ⟨⟨j1, hj1⟩, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨⟨j2, hj2⟩, _, heq⟩
  have hlt1 : j1 < (n / 2) / S0 := Finset.mem_range.mp hj1
  have hlt2 : j2 < (n / 2) / S0 := Finset.mem_range.mp hj2
  have hv : a2.val * ((n / 2) / S0) + j2 = a1.val * ((n / 2) / S0) + j1 := congrArg Fin.val heq
  have ha : a1.val = a2.val := by
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : (a1.val + 1) * ((n / 2) / S0) ≤ a2.val * ((n / 2) / S0) :=
        Nat.mul_le_mul_right _ hlt
      have : a1.val * ((n / 2) / S0) + ((n / 2) / S0) = (a1.val + 1) * ((n / 2) / S0) := by ring
      omega
    · have : (a2.val + 1) * ((n / 2) / S0) ≤ a1.val * ((n / 2) / S0) :=
        Nat.mul_le_mul_right _ hgt
      have : a2.val * ((n / 2) / S0) + ((n / 2) / S0) = (a2.val + 1) * ((n / 2) / S0) := by ring
      omega
  exact hne (Fin.ext ha)

/-- Disjoint root tuples `Xof i : Fin kn → Fin n` for `i : Fin ((n - S0 * ((n / 2) / S0)) / kn)`. -/
def rootTupleH2 (n S0 kn : ℕ) (i : Fin ((n - S0 * ((n / 2) / S0)) / kn)) (t : Fin kn) : Fin n :=
  ⟨S0 * ((n / 2) / S0) + i.val * kn + t.val, by
    have h1 : i.val * kn + kn = (i.val + 1) * kn := by ring
    have h2 : (i.val + 1) * kn ≤ ((n - S0 * ((n / 2) / S0)) / kn) * kn :=
      Nat.mul_le_mul_right kn i.isLt
    have h3 : ((n - S0 * ((n / 2) / S0)) / kn) * kn ≤ n - S0 * ((n / 2) / S0) :=
      Nat.div_mul_le_self _ _
    have h4 : S0 * ((n / 2) / S0) ≤ n / 2 := Nat.mul_div_le (n / 2) S0
    have ht := t.isLt
    omega⟩

lemma rootTupleH2_ge (n S0 kn : ℕ) (i : Fin ((n - S0 * ((n / 2) / S0)) / kn)) (t : Fin kn) :
    S0 * ((n / 2) / S0) ≤ (rootTupleH2 n S0 kn i t).val := by
  dsimp only [rootTupleH2]; omega

lemma rootTupleH2_inj (n S0 kn : ℕ) (i : Fin ((n - S0 * ((n / 2) / S0)) / kn)) :
    Function.Injective (rootTupleH2 n S0 kn i) := by
  intro t1 t2 h
  have hv := congrArg Fin.val h
  dsimp only [rootTupleH2] at hv
  exact Fin.ext (by omega)

lemma rootTupleH2_disj_root {n S0 kn : ℕ}
    {i1 i2 : Fin ((n - S0 * ((n / 2) / S0)) / kn)} (hne : i1 ≠ i2) (t1 t2 : Fin kn) :
    rootTupleH2 n S0 kn i1 t1 ≠ rootTupleH2 n S0 kn i2 t2 := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [rootTupleH2] at hv
  have ht1 := t1.isLt; have ht2 := t2.isLt
  have hi : i1.val = i2.val := by
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : (i1.val + 1) * kn ≤ i2.val * kn := Nat.mul_le_mul_right kn hlt
      have : i1.val * kn + kn = (i1.val + 1) * kn := by ring
      omega
    · have : (i2.val + 1) * kn ≤ i1.val * kn := Nat.mul_le_mul_right kn hgt
      have : i2.val * kn + kn = (i2.val + 1) * kn := by ring
      omega
  exact hne (Fin.ext hi)

lemma rootTupleH2_ne_poolW {n S0 kn : ℕ}
    (i : Fin ((n - S0 * ((n / 2) / S0)) / kn)) (t : Fin kn)
    (a : Fin S0) {v : Fin n} (hv : v ∈ poolW n S0 a) :
    v ≠ rootTupleH2 n S0 kn i t := by
  intro h
  have hlt := mem_poolW_lt hv
  have hge := rootTupleH2_ge n S0 kn i t
  rw [h] at hlt; omega

/-- Internal edges of pool `W_a`. -/
def poolIntEdges (n S0 : ℕ) (a : Fin S0) : Finset (Sym2 (Fin n)) :=
  (allEdges n).filter (fun e => ∀ v ∈ e, v ∈ poolW n S0 a)

/-- All internal edges across all `S0` pools. -/
def allPoolIntEdges (n S0 : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.biUnion (poolIntEdges n S0)

/-- Cross edges between root tuple `i` and pool `W_a`. -/
def crossEdgesIA (n S0 kn : ℕ) (i : Fin ((n - S0 * ((n / 2) / S0)) / kn)) (a : Fin S0) :
    Finset (Sym2 (Fin n)) :=
  (allEdges n).filter (fun e => (∃ t : Fin kn, rootTupleH2 n S0 kn i t ∈ e) ∧
    (∃ v ∈ poolW n S0 a, v ∈ e))

/-- Cross edges incident to root tuple `i`. -/
def crossEdgesI (n S0 kn : ℕ) (i : Fin ((n - S0 * ((n / 2) / S0)) / kn)) :
    Finset (Sym2 (Fin n)) :=
  Finset.univ.biUnion (crossEdgesIA n S0 kn i)

/-- All cross edges across all `i` and `a`. -/
def allCrossEdges (n S0 kn : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.biUnion (crossEdgesI n S0 kn)

lemma allPoolIntEdges_subset (n S0 : ℕ) : allPoolIntEdges n S0 ⊆ allEdges n := by
  intro e he
  rcases Finset.mem_biUnion.mp he with ⟨a, _, ha⟩
  exact (Finset.mem_filter.mp ha).1

lemma crossEdgesIA_subset (n S0 kn : ℕ) (i : Fin ((n - S0 * ((n / 2) / S0)) / kn)) (a : Fin S0) :
    crossEdgesIA n S0 kn i a ⊆ allEdges n :=
  Finset.filter_subset _ _

lemma crossEdgesI_subset (n S0 kn : ℕ) (i : Fin ((n - S0 * ((n / 2) / S0)) / kn)) :
    crossEdgesI n S0 kn i ⊆ allEdges n := by
  intro e he
  rcases Finset.mem_biUnion.mp he with ⟨a, _, ha⟩
  exact crossEdgesIA_subset n S0 kn i a ha

lemma allCrossEdges_subset (n S0 kn : ℕ) : allCrossEdges n S0 kn ⊆ allEdges n := by
  intro e he
  rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
  exact crossEdgesI_subset n S0 kn i hi

lemma disjoint_allPoolIntEdges_allCrossEdges (n S0 kn : ℕ) :
    Disjoint (allPoolIntEdges n S0) (allCrossEdges n S0 kn) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  rcases Finset.mem_biUnion.mp h1 with ⟨a, _, ha⟩
  rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩
  rcases Finset.mem_biUnion.mp hi with ⟨a', _, ha'⟩
  have hlt := (Finset.mem_filter.mp ha).2
  rcases (Finset.mem_filter.mp ha').2.1 with ⟨t, ht⟩
  exact rootTupleH2_ne_poolW i t a (hlt _ ht) rfl

lemma pairwiseDisjoint_crossEdgesIA (n S0 kn : ℕ) (i : Fin ((n - S0 * ((n / 2) / S0)) / kn)) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin S0)) (crossEdgesIA n S0 kn i) := by
  intro a1 _ a2 _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro e h1 h2
  rcases (Finset.mem_filter.mp h1).2 with ⟨⟨t1, ht1⟩, ⟨v1, hv1W, hv1e⟩⟩
  rcases (Finset.mem_filter.mp h2).2 with ⟨_, ⟨v2, hv2W, hv2e⟩⟩
  -- `e` has two vertices: `rootTupleH2 ... i t1` (≥ S0*n1) and `v1` (< S0*n1), so `v2 = v1`!
  induction e using Sym2.ind with | _ u w =>
  rw [Sym2.mem_iff] at ht1 hv1e hv2e
  have hne1 : v1 ≠ rootTupleH2 n S0 kn i t1 := rootTupleH2_ne_poolW i t1 a1 hv1W
  have hne2 : v2 ≠ rootTupleH2 n S0 kn i t1 := rootTupleH2_ne_poolW i t1 a2 hv2W
  have hv12 : v1 = v2 := by
    rcases ht1 with rfl | rfl <;> rcases hv1e with h1' | h1' <;> rcases hv2e with h2' | h2'
    · exact absurd h1' hne1
    · exact absurd h1' hne1
    · exact absurd h2' hne2
    · exact h1'.trans h2'.symm
    · exact h1'.trans h2'.symm
    · exact absurd h2' hne2
    · exact absurd h1' hne1
    · exact absurd h1' hne1
  subst hv12
  exact Finset.disjoint_left.mp (disjoint_poolW hne) hv1W hv2W

lemma pairwiseDisjoint_crossEdgesI (n S0 kn : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin ((n - S0 * ((n / 2) / S0)) / kn)))
      (crossEdgesI n S0 kn) := by
  intro i1 _ i2 _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro e h1 h2
  rcases Finset.mem_biUnion.mp h1 with ⟨a1, _, ha1⟩
  rcases Finset.mem_biUnion.mp h2 with ⟨a2, _, ha2⟩
  rcases (Finset.mem_filter.mp ha1).2 with ⟨⟨t1, ht1⟩, ⟨v1, hv1W, hv1e⟩⟩
  rcases (Finset.mem_filter.mp ha2).2 with ⟨⟨t2, ht2⟩, _⟩
  induction e using Sym2.ind with | _ u w =>
  rw [Sym2.mem_iff] at ht1 ht2 hv1e
  have hne1 : v1 ≠ rootTupleH2 n S0 kn i1 t1 := rootTupleH2_ne_poolW i1 t1 a1 hv1W
  have hne2 : v1 ≠ rootTupleH2 n S0 kn i2 t2 := rootTupleH2_ne_poolW i2 t2 a1 hv1W
  have h12 : rootTupleH2 n S0 kn i1 t1 = rootTupleH2 n S0 kn i2 t2 := by
    rcases hv1e with rfl | rfl <;> rcases ht1 with h1' | h1' <;> rcases ht2 with h2' | h2'
    · exact absurd h1'.symm hne1
    · exact absurd h1'.symm hne1
    · exact absurd h2'.symm hne2
    · exact h1'.trans h2'.symm
    · exact h1'.trans h2'.symm
    · exact absurd h2'.symm hne2
    · exact absurd h1'.symm hne1
    · exact absurd h1'.symm hne1
  exact rootTupleH2_disj_root hne t1 t2 h12

/-! ## Part 3: Cycle Count Chebyshev & Overlap Markov Inside a Single Pool `W_a` -/

/-- Injective `3*p`-tuples inside `poolW n S0 a`. -/
def injPoolTuples (p n S0 : ℕ) (a : Fin S0) : Finset (Fin (3 * p) → Fin n) :=
  Finset.univ.filter (fun z => Function.Injective z ∧ ∀ j, z j ∈ poolW n S0 a)

/-- Directed `3*p`-cycles in `poolW n S0 a` present in edge set `T`. -/
def cycInPool {p n S0 : ℕ} (hp : 2 ≤ p) (a : Fin S0) (T : Finset (Sym2 (Fin n))) :
    Finset (Fin (3 * p) → Fin n) :=
  (injPoolTuples p n S0 a).filter (fun z => cycEdgesH2 hp z ⊆ T)

lemma card_injPoolTuples_ge (p n S0 : ℕ) (a : Fin S0)
    (hn1 : 2 * (3 * p) ≤ (n / 2) / S0) :
    ((((n / 2) / S0 : ℕ) : ℝ) / 2) ^ (3 * p) ≤ ((injPoolTuples p n S0 a).card : ℝ) := by
  set n1 := (n / 2) / S0
  -- Exact count is `n1.descFactorial (3 * p)` via injection from `Fin (3*p) ↪ poolW n S0 a`
  have hcard_eq : (injPoolTuples p n S0 a).card = n1.descFactorial (3 * p) := by
    have hbij : (injPoolTuples p n S0 a).card = Fintype.card (Fin (3 * p) ↪ {v : Fin n // v ∈ poolW n S0 a}) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun z hz =>
          ⟨fun j => ⟨z j, (Finset.mem_filter.mp hz).2.2 j⟩,
            fun j1 j2 h => (Finset.mem_filter.mp hz).2.1 (congrArg Subtype.val h)⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro z1 _ z2 _ h
        funext j
        have := congrArg (fun f => (f j).val) h
        exact this
      · intro f _
        refine ⟨fun j => (f j).val, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun j => (f j).2⟩
          intro j1 j2 h; exact f.injective (Subtype.ext h)
        · ext j; rfl
    rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, card_poolW]
  rw [hcard_eq]
  have hdesc : ∀ k : ℕ, k ≤ 3 * p → (((n1 : ℝ) / 2) ^ k) ≤ (n1.descFactorial k : ℝ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']
      have h1 : (n1 : ℝ) / 2 ≤ ((n1 - k : ℕ) : ℝ) := by
        have hk_le : k ≤ n1 := by omega
        rw [Nat.cast_sub hk_le]
        have : (2 * k : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast (show 2 * k ≤ n1 by omega)
        linarith
      exact mul_le_mul h1 (ih (by omega)) (by positivity) (by positivity)
  exact hdesc (3 * p) le_rfl

lemma card_injPoolTuples_le (p n S0 : ℕ) (a : Fin S0) :
    (injPoolTuples p n S0 a).card ≤ ((n / 2) / S0) ^ (3 * p) := by
  have hcard_le : (injPoolTuples p n S0 a).card ≤
      Fintype.card (Fin (3 * p) → {v : Fin n // v ∈ poolW n S0 a}) := by
    rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn
      (fun x j => ⟨x.1 j, (Finset.mem_filter.mp x.2).2.2 j⟩)
      (fun _ _ => Finset.mem_univ _) ?_
    intro x1 _ x2 _ h
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val (congrFun h j)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_poolW] at hcard_le
  exact hcard_le

lemma cycEdgesH2_subset_poolIntEdges {p n S0 : ℕ} (hp : 2 ≤ p) {a : Fin S0}
    {z : Fin (3 * p) → Fin n} (hz : z ∈ injPoolTuples p n S0 a) :
    cycEdgesH2 hp z ⊆ poolIntEdges n S0 a := by
  rcases (Finset.mem_filter.mp hz).2 with ⟨hinj, hW⟩
  intro e he
  rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · rw [mem_allEdges, Sym2.mk_isDiag_iff]
    intro heq
    have hj := hinj heq
    have hv : j.val = (j.val + 1) % (3 * p) := congrArg Fin.val hj
    have hjlt := j.isLt
    by_cases hlast : j.val + 1 < 3 * p
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : j.val + 1 = 3 * p := by omega
      rw [this, Nat.mod_self] at hv; omega
  · intro v hv
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact hW j
    · exact hW _

lemma card_sdiff_cycEdgesH2_ge {p n : ℕ} (hp : 2 ≤ p)
    {z1 z2 : Fin (3 * p) → Fin n} (hz2 : Function.Injective z2) :
    3 * p - internalEdgesH2 (by omega : 0 < 3 * p)
        (Finset.univ.filter (fun j => z2 j ∈ Finset.univ.image z1)) ≤
      (cycEdgesH2 hp z2 \ cycEdgesH2 hp z1).card := by
  have hP : 0 < 3 * p := by omega
  let S_in := Finset.univ.filter (fun j : Fin (3 * p) => z2 j ∈ Finset.univ.image z1)
  have hinter : (cycEdgesH2 hp z2 ∩ cycEdgesH2 hp z1).card ≤ internalEdgesH2 hP S_in := by
    let cycIn : Finset (Sym2 (Fin n)) :=
      (S_in.filter (fun j => cycPrev hP j ∈ S_in)).image (fun j => s(z2 (cycPrev hP j), z2 j))
    have hsub : cycEdgesH2 hp z2 ∩ cycEdgesH2 hp z1 ⊆ cycIn := by
      intro e he
      rw [Finset.mem_inter] at he
      rcases Finset.mem_image.mp he.1 with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp he.2 with ⟨k, _, hk⟩
      have hj1 : z2 j ∈ Finset.univ.image z1 := by
        rw [Sym2.eq_iff] at hk
        rcases hk with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h1⟩
        · exact Finset.mem_image.mpr ⟨cycNext hP k, Finset.mem_univ _, h2⟩
      have hj2 : z2 (cycNext hP j) ∈ Finset.univ.image z1 := by
        rw [Sym2.eq_iff] at hk
        rcases hk with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Finset.mem_image.mpr ⟨cycNext hP k, Finset.mem_univ _, h2⟩
        · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h1⟩
      refine Finset.mem_image.mpr ⟨cycNext hP j, ?_, by rw [cycPrev_cycNext]⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2⟩, ?_⟩
      rw [cycPrev_cycNext]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hsdiff : (cycEdgesH2 hp z2 \ cycEdgesH2 hp z1).card =
      (cycEdgesH2 hp z2).card - (cycEdgesH2 hp z2 ∩ cycEdgesH2 hp z1).card := by
    rw [Finset.card_sdiff, Finset.inter_comm]
  rw [hsdiff, card_cycEdgesH2 hp hz2]
  dsimp only [S_in] at hinter
  omega

/-- Strict upper bound `internalEdgesH2 S ≤ S.card - 1` for every nonempty proper `S ⊂ Fin P`. -/
lemma internalEdgesH2_le_sub_one {P : ℕ} (hP : 0 < P) (S : Finset (Fin P))
    (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    internalEdgesH2 hP S ≤ S.card - 1 := by
  let Starts := S.filter (fun j => cycPrev hP j ∉ S)
  have hcard_split : S.card = internalEdgesH2 hP S + Starts.card := by
    dsimp only [internalEdgesH2, Starts]
    have hunion : S = S.filter (fun j => cycPrev hP j ∈ S) ∪ S.filter (fun j => cycPrev hP j ∉ S) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (S.filter (fun j => cycPrev hP j ∈ S))
        (S.filter (fun j => cycPrev hP j ∉ S)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2; rw [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    conv_lhs => rw [hunion]
    exact Finset.card_union_of_disjoint hdisj
  have hStarts_ne : Starts.Nonempty := by
    -- Pick `u ∉ S` and `v ∈ S`, walk forward from `u` to first vertex in `S`.
    have hex_out : ∃ u : Fin P, u ∉ S := by
      by_contra hall; push Not at hall
      exact hproper (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex_out with ⟨u, hu⟩
    rcases hne with ⟨v, hv⟩
    have hex_m : ∃ m : ℕ, 1 ≤ m ∧ ⟨(u.val + m) % P, Nat.mod_lt _ hP⟩ ∈ S := by
      let m := (v.val + P - u.val) % P
      by_cases hm0 : m = 0
      · exfalso
        dsimp only [m] at hm0
        rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨c, hc⟩
        have hc1 : c = 1 := by
          rcases c with _ | _ | c
          · omega
          · rfl
          · have hlt2 : v.val + P - u.val < 2 * P := by have := u.isLt; have := v.isLt; omega
            nlinarith only [hc, hlt2, hP]
        subst hc1
        have huv : u = v := Fin.ext (by omega)
        subst huv; exact hu hv
      · refine ⟨m, by omega, ?_⟩
        convert hv using 1; apply Fin.ext; dsimp only [m]
        have hu' := u.isLt; have hv' := v.isLt
        by_cases hle : u.val ≤ v.val
        · rw [show v.val + P - u.val = (v.val - u.val) + P by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : v.val - u.val < P),
            show u.val + (v.val - u.val) = v.val by omega, Nat.mod_eq_of_lt hv']
        · rw [Nat.mod_eq_of_lt (by omega : v.val + P - u.val < P),
            show u.val + (v.val + P - u.val) = v.val + P by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hv']
    let m0 := Nat.find hex_m
    have hm0_spec := Nat.find_spec hex_m
    refine ⟨⟨(u.val + m0) % P, Nat.mod_lt _ hP⟩, Finset.mem_filter.mpr ⟨hm0_spec.2, ?_⟩⟩
    have hprev_eq : cycPrev hP ⟨(u.val + m0) % P, Nat.mod_lt _ hP⟩ =
        ⟨(u.val + (m0 - 1)) % P, Nat.mod_lt _ hP⟩ := by
      have h1 : ((u.val + (m0 - 1)) % P + 1) % P = (u.val + m0) % P := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show u.val + (m0 - 1) + 1 = u.val + m0 by omega]
      have h3 : cycNext hP ⟨(u.val + (m0 - 1)) % P, Nat.mod_lt _ hP⟩ =
          ⟨(u.val + m0) % P, Nat.mod_lt _ hP⟩ := Fin.ext h1
      rw [← h3, cycPrev_cycNext]
    rw [hprev_eq]
    by_cases hm1 : m0 = 1
    · simpa [hm1, Nat.mod_eq_of_lt u.isLt] using hu
    · intro hmem
      exact Nat.find_min hex_m (by omega : m0 - 1 < m0) ⟨by omega, hmem⟩
  have hc_pos : 1 ≤ Starts.card := Finset.one_le_card.mpr hStarts_ne
  omega

/-- Counting helper: for fixed `z1 : Fin P → Fin n` and `S : Finset (Fin P)`, the number of
`z2 ∈ injPoolTuples p n S0 a` with `{j | z2 j ∈ image z1 univ} = S` is at most
`(3 * p) ^ S.card * ((n / 2) / S0) ^ (3 * p - S.card)`. -/
lemma card_overlap_fiber_le {p n S0 : ℕ} (a : Fin S0)
    (z1 : Fin (3 * p) → Fin n) (S : Finset (Fin (3 * p))) :
    ((injPoolTuples p n S0 a).filter (fun z2 =>
      Finset.univ.filter (fun j => z2 j ∈ Finset.univ.image z1) = S)).card ≤
    (3 * p) ^ S.card * ((n / 2) / S0) ^ (3 * p - S.card) := by
  let F := (injPoolTuples p n S0 a).filter (fun z2 =>
    Finset.univ.filter (fun j => z2 j ∈ Finset.univ.image z1) = S)
  let U1 := Finset.univ.image z1
  let W := poolW n S0 a
  let splitFn (x : {z2 // z2 ∈ F}) :
      ({j : Fin (3 * p) // j ∈ S} → {v : Fin n // v ∈ U1}) ×
      ({j : Fin (3 * p) // j ∉ S} → {v : Fin n // v ∈ W}) :=
    (fun j => ⟨x.1 j.1, by
      have hS := (Finset.mem_filter.mp x.2).2
      have hj : j.1 ∈ Finset.univ.filter (fun j => x.1 j ∈ U1) := by rw [hS]; exact j.2
      exact (Finset.mem_filter.mp hj).2⟩,
     fun j => ⟨x.1 j.1, (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2.2 j.1⟩)
  have hle : F.card ≤ Fintype.card (({j : Fin (3 * p) // j ∈ S} → {v : Fin n // v ∈ U1}) ×
      ({j : Fin (3 * p) // j ∉ S} → {v : Fin n // v ∈ W})) := by
    rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn splitFn (fun _ _ => Finset.mem_univ _) ?_
    intro x1 _ x2 _ heq
    apply Subtype.ext; funext j
    by_cases hj : j ∈ S
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst heq) ⟨j, hj⟩)
    · exact congrArg Subtype.val (congrFun (congrArg Prod.snd heq) ⟨j, hj⟩)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, card_poolW] at hle
  have hnot : Fintype.card {j : Fin (3 * p) // j ∉ S} = 3 * p - S.card := by
    have h1 : Fintype.card {j : Fin (3 * p) // j ∉ S} = (Finset.univ \ S).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨j, hj⟩ => ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩
          invFun := fun ⟨j, hj⟩ => ⟨j, (Finset.mem_sdiff.mp hj).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hnot] at hle
  have hU1 : U1.card ≤ 3 * p := Finset.card_image_le.trans (by simp)
  exact hle.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hU1 S.card))

/-- Counting helper: for fixed `z1 : Fin P → Fin n`, the number of injective `z2 : Fin P → Fin n`
with `∀ j, z2 j ∈ image z1 univ` is at most `(3 * p)!`. -/
lemma card_same_range_le {p n : ℕ} (z1 : Fin (3 * p) → Fin n)
    (F : Finset (Fin (3 * p) → Fin n))
    (hF : ∀ z2 ∈ F, Function.Injective z2 ∧ ∀ j, z2 j ∈ Finset.univ.image z1) :
    F.card ≤ Nat.factorial (3 * p) := by
  let U1 := Finset.univ.image z1
  have hU1_le : U1.card ≤ 3 * p := Finset.card_image_le.trans (by simp)
  have hle : F.card ≤ Fintype.card (Fin (3 * p) ↪ {v : Fin n // v ∈ U1}) := by
    rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn
      (fun x => ⟨fun j => ⟨x.1 j, (hF x.1 x.2).2 j⟩,
        fun j1 j2 h => (hF x.1 x.2).1 (congrArg Subtype.val h)⟩)
      (fun _ _ => Finset.mem_univ _) ?_
    intro x1 _ x2 _ h
    apply Subtype.ext; funext j
    exact congrArg (fun f => (f j).val) h
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe] at hle
  have hdesc : U1.card.descFactorial (3 * p) ≤ (3 * p).descFactorial (3 * p) := by
    have hmono : ∀ m (a b : ℕ), a ≤ b → a.descFactorial m ≤ b.descFactorial m := by
      intro m
      induction m with
      | zero => intro _ _ _; simp
      | succ m ih =>
        intro a b hab
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
        exact Nat.mul_le_mul (Nat.sub_le_sub_right hab m) (ih a b hab)
    exact hmono (3 * p) U1.card (3 * p) hU1_le
  rw [Nat.descFactorial_self] at hdesc
  exact hle.trans hdesc

/-- Proper-overlap sum `Δ_proper a T` for a pool `W_a` and internal edge set `T`. -/
noncomputable def deltaProper {p q n S0 : ℕ} (hp : 2 ≤ p) (pr : I) (a : Fin S0)
    (T : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ z1 ∈ cycInPool hp a T,
    ∑ z2 ∈ (cycInPool hp a T).filter (fun z2 =>
        (∃ j : Fin (3 * p), z2 j ∈ Finset.univ.image z1) ∧
        (∃ j : Fin (3 * p), z2 j ∉ Finset.univ.image z1)),
      (pr : ℝ) ^ (2 * (3 * (q - p)) -
        (Finset.univ.filter (fun t : Fin (3 * (q - p)) =>
          z1 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩) =
          z2 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩))).card)

/-- Expected value bound `E[Δ_proper] ≤ (2 * 3 * p)^(3 * p) * n^{-1/(3 * q)}`. -/
lemma gExp_deltaProper_le {p q n S0 : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hn : 1 ≤ n)
    (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-(p : ℝ) / (q : ℝ))) (a : Fin S0) :
    gExp n pr (fun G => deltaProper (q := q) hp pr a (edgeFinset n G ∩ allPoolIntEdges n S0)) ≤
      ((2 * (3 * p) : ℝ) ^ (3 * p)) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by
  have hpr_nn : (0 : ℝ) ≤ (pr : ℝ) := unitInterval.nonneg pr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  let I_a := injPoolTuples p n S0 a
  let Pairs := (I_a ×ˢ I_a).filter (fun zz =>
    (∃ j : Fin (3 * p), zz.2 j ∈ Finset.univ.image zz.1) ∧
    (∃ j : Fin (3 * p), zz.2 j ∉ Finset.univ.image zz.1))
  let eqCnt (z1 z2 : Fin (3 * p) → Fin n) : ℕ :=
    (Finset.univ.filter (fun t : Fin (3 * (q - p)) =>
      z1 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩) =
      z2 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩))).card
  -- Rewrite `deltaProper` as a sum over `Pairs` with indicators `cycEdges z1 ∪ cycEdges z2 ⊆ edgeFinset n G`
  have hrew : ∀ G : SimpleGraph (Fin n),
      deltaProper (q := q) hp pr a (edgeFinset n G ∩ allPoolIntEdges n S0) =
      ∑ zz ∈ Pairs,
        if (cycEdgesH2 hp zz.1 ∪ cycEdgesH2 hp zz.2) ⊆ edgeFinset n G then
          (pr : ℝ) ^ (2 * (3 * (q - p)) - eqCnt zz.1 zz.2)
        else 0 := by
    intro G
    dsimp only [deltaProper]
    have hmem_cyc : ∀ z ∈ I_a,
        z ∈ cycInPool hp a (edgeFinset n G ∩ allPoolIntEdges n S0) ↔
        cycEdgesH2 hp z ⊆ edgeFinset n G := by
      intro z hz
      simp only [cycInPool, Finset.mem_filter, Finset.subset_inter_iff]
      have hsub_int : cycEdgesH2 hp z ⊆ allPoolIntEdges n S0 :=
        (cycEdgesH2_subset_poolIntEdges hp hz).trans
          (Finset.subset_biUnion_of_mem (u := poolIntEdges n S0) (Finset.mem_univ a))
      exact ⟨fun h => h.2.1, fun h => ⟨hz, h, hsub_int⟩⟩
    trans ∑ z1 ∈ I_a, ∑ z2 ∈ I_a,
        if (z1 ∈ cycInPool hp a (edgeFinset n G ∩ allPoolIntEdges n S0) ∧
            z2 ∈ cycInPool hp a (edgeFinset n G ∩ allPoolIntEdges n S0) ∧
            (∃ j, z2 j ∈ Finset.univ.image z1) ∧ (∃ j, z2 j ∉ Finset.univ.image z1)) then
          (pr : ℝ) ^ (2 * (3 * (q - p)) - eqCnt z1 z2)
        else 0
    · have h1 : ∀ z1 ∈ I_a,
          (if z1 ∈ cycInPool hp a (edgeFinset n G ∩ allPoolIntEdges n S0) then
            ∑ z2 ∈ (cycInPool hp a (edgeFinset n G ∩ allPoolIntEdges n S0)).filter
              (fun z2 => (∃ j, z2 j ∈ Finset.univ.image z1) ∧ ∃ j, z2 j ∉ Finset.univ.image z1),
              (pr : ℝ) ^ (2 * (3 * (q - p)) - eqCnt z1 z2)
          else 0) =
          ∑ z2 ∈ I_a,
            if (z1 ∈ cycInPool hp a (edgeFinset n G ∩ allPoolIntEdges n S0) ∧
                z2 ∈ cycInPool hp a (edgeFinset n G ∩ allPoolIntEdges n S0) ∧
                (∃ j, z2 j ∈ Finset.univ.image z1) ∧ (∃ j, z2 j ∉ Finset.univ.image z1)) then
              (pr : ℝ) ^ (2 * (3 * (q - p)) - eqCnt z1 z2)
            else 0 := by
        intro z1 _
        by_cases hz1 : z1 ∈ cycInPool hp a (edgeFinset n G ∩ allPoolIntEdges n S0)
        · simp only [hz1, ↓reduceIte, true_and]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext z2
          simp only [Finset.mem_filter, cycInPool]
          tauto
        · simp [hz1]
      calc ∑ z1 ∈ cycInPool hp a (edgeFinset n G ∩ allPoolIntEdges n S0),
              ∑ z2 ∈ (cycInPool hp a (edgeFinset n G ∩ allPoolIntEdges n S0)).filter
                (fun z2 => (∃ j, z2 j ∈ Finset.univ.image z1) ∧ ∃ j, z2 j ∉ Finset.univ.image z1),
                (pr : ℝ) ^ (2 * (3 * (q - p)) - eqCnt z1 z2)
        _ = ∑ z1 ∈ I_a,
              if z1 ∈ cycInPool hp a (edgeFinset n G ∩ allPoolIntEdges n S0) then
                ∑ z2 ∈ (cycInPool hp a (edgeFinset n G ∩ allPoolIntEdges n S0)).filter
                  (fun z2 => (∃ j, z2 j ∈ Finset.univ.image z1) ∧ ∃ j, z2 j ∉ Finset.univ.image z1),
                  (pr : ℝ) ^ (2 * (3 * (q - p)) - eqCnt z1 z2)
              else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext z1; simp only [Finset.mem_filter, cycInPool]; tauto
        _ = _ := Finset.sum_congr rfl h1
    · rw [← Finset.sum_product']
      dsimp only [Pairs]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun zz hzz => ?_)
      rcases Finset.mem_product.mp hzz with ⟨hz1, hz2⟩
      simp only [hmem_cyc zz.1 hz1, hmem_cyc zz.2 hz2, Finset.union_subset_iff]
      split_ifs <;> tauto
  simp_rw [hrew]
  rw [gExp_sum]
  -- Evaluate each pair's expectation
  have hpair_exp : ∀ zz ∈ Pairs,
      gExp n pr (fun G => if (cycEdgesH2 hp zz.1 ∪ cycEdgesH2 hp zz.2) ⊆ edgeFinset n G then
        (pr : ℝ) ^ (2 * (3 * (q - p)) - eqCnt zz.1 zz.2) else 0) =
      (pr : ℝ) ^ ((cycEdgesH2 hp zz.1 ∪ cycEdgesH2 hp zz.2).card + (2 * (3 * (q - p)) - eqCnt zz.1 zz.2)) := by
    intro zz hzz
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hzz).1 with ⟨hz1, hz2⟩
    have hE_sub : cycEdgesH2 hp zz.1 ∪ cycEdgesH2 hp zz.2 ⊆ allEdges n :=
      Finset.union_subset
        ((cycEdgesH2_subset_poolIntEdges hp hz1).trans (Finset.filter_subset _ _))
        ((cycEdgesH2_subset_poolIntEdges hp hz2).trans (Finset.filter_subset _ _))
    have hfac : gExp n pr (fun G => if (cycEdgesH2 hp zz.1 ∪ cycEdgesH2 hp zz.2) ⊆ edgeFinset n G then
        (pr : ℝ) ^ (2 * (3 * (q - p)) - eqCnt zz.1 zz.2) else 0) =
        (pr : ℝ) ^ (2 * (3 * (q - p)) - eqCnt zz.1 zz.2) *
          gExp n pr (fun G => if (cycEdgesH2 hp zz.1 ∪ cycEdgesH2 hp zz.2) ⊆ edgeFinset n G then (1 : ℝ) else 0) := by
      simp only [gExp, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun G _ => ?_)
      split_ifs <;> ring
    rw [hfac, gExp_indicator_pred, binomialRandom_real_all_edges n pr _ hE_sub, ← pow_add, add_comm]
  rw [Finset.sum_congr rfl hpair_exp]
  -- Group `Pairs` by `z1 ∈ I_a` and `S = {j | z2 j ∈ image z1 univ}` (nonempty proper)
  let properNonempty : Finset (Finset (Fin (3 * p))) :=
    Finset.univ.filter (fun S => S.Nonempty ∧ S ≠ Finset.univ)
  have hsum_le :
      ∑ zz ∈ Pairs, (pr : ℝ) ^ ((cycEdgesH2 hp zz.1 ∪ cycEdgesH2 hp zz.2).card +
          (2 * (3 * (q - p)) - eqCnt zz.1 zz.2)) ≤
      ∑ z1 ∈ I_a, ∑ S ∈ properNonempty,
        ((3 * p : ℝ) ^ S.card * (n : ℝ) ^ (3 * p - S.card)) *
          (pr : ℝ) ^ (3 * q + (3 * q - totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S)) := by
    have hsplit_p : ∑ zz ∈ Pairs, (pr : ℝ) ^ ((cycEdgesH2 hp zz.1 ∪ cycEdgesH2 hp zz.2).card +
          (2 * (3 * (q - p)) - eqCnt zz.1 zz.2)) =
        ∑ z1 ∈ I_a, ∑ z2 ∈ I_a.filter (fun z2 =>
          (∃ j, z2 j ∈ Finset.univ.image z1) ∧ ∃ j, z2 j ∉ Finset.univ.image z1),
          (pr : ℝ) ^ ((cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card +
            (2 * (3 * (q - p)) - eqCnt z1 z2)) := by
      dsimp only [Pairs]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun z1 _ => ?_)
      rw [Finset.sum_filter]
    rw [hsplit_p]
    apply Finset.sum_le_sum
    intro z1 hz1
    have hpart : I_a.filter (fun z2 => (∃ j, z2 j ∈ Finset.univ.image z1) ∧ ∃ j, z2 j ∉ Finset.univ.image z1) ⊆
        properNonempty.biUnion (fun S => I_a.filter (fun z2 =>
          Finset.univ.filter (fun j => z2 j ∈ Finset.univ.image z1) = S)) := by
      intro z2 hz2
      rcases Finset.mem_filter.mp hz2 with ⟨hz2I, ⟨j1, hj1⟩, ⟨j2, hj2⟩⟩
      refine Finset.mem_biUnion.mpr ⟨Finset.univ.filter (fun j => z2 j ∈ Finset.univ.image z1), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩⟩, ?_⟩
        intro hall
        have : j2 ∈ Finset.univ.filter (fun j => z2 j ∈ Finset.univ.image z1) := by
          rw [hall]; exact Finset.mem_univ _
        exact hj2 (Finset.mem_filter.mp this).2
      · exact Finset.mem_filter.mpr ⟨hz2I, rfl⟩
    have hdisj_fib : Set.PairwiseDisjoint (properNonempty : Set (Finset (Fin (3 * p))))
        (fun S => I_a.filter (fun z2 => Finset.univ.filter (fun j => z2 j ∈ Finset.univ.image z1) = S)) := by
      intro S1 _ S2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro z2 h1 h2; rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    calc ∑ z2 ∈ I_a.filter (fun z2 => (∃ j, z2 j ∈ Finset.univ.image z1) ∧ ∃ j, z2 j ∉ Finset.univ.image z1),
          (pr : ℝ) ^ ((cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card + (2 * (3 * (q - p)) - eqCnt z1 z2))
      _ ≤ ∑ S ∈ properNonempty,
            ∑ z2 ∈ I_a.filter (fun z2 => Finset.univ.filter (fun j => z2 j ∈ Finset.univ.image z1) = S),
              (pr : ℝ) ^ ((cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card + (2 * (3 * (q - p)) - eqCnt z1 z2)) := by
          rw [← Finset.sum_biUnion hdisj_fib]
          exact Finset.sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ => by positivity)
      _ ≤ ∑ S ∈ properNonempty,
            ((3 * p : ℝ) ^ S.card * (n : ℝ) ^ (3 * p - S.card)) *
              (pr : ℝ) ^ (3 * q + (3 * q - totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S)) := by
          apply Finset.sum_le_sum
          intro S _
          set F_S := I_a.filter (fun z2 => Finset.univ.filter (fun j => z2 j ∈ Finset.univ.image z1) = S)
          have hterm_le : ∀ z2 ∈ F_S,
              (pr : ℝ) ^ ((cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card + (2 * (3 * (q - p)) - eqCnt z1 z2)) ≤
              (pr : ℝ) ^ (3 * q + (3 * q - totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S)) := by
            intro z2 hz2
            rcases Finset.mem_filter.mp hz2 with ⟨hz2I, hS2⟩
            have hinj1 : Function.Injective z1 := (Finset.mem_filter.mp hz1).2.1
            have hinj2 : Function.Injective z2 := (Finset.mem_filter.mp hz2I).2.1
            have hcyc_ge : 3 * p + (3 * p - internalEdgesH2 (by omega : 0 < 3 * p) S) ≤
                (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card := by
              have hu : (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card =
                  (cycEdgesH2 hp z1).card + (cycEdgesH2 hp z2 \ cycEdgesH2 hp z1).card := by
                rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
              rw [hu, card_cycEdgesH2 hp hinj1]
              have hsd := card_sdiff_cycEdgesH2_ge hp hinj2 (z1 := z1)
              rw [hS2] at hsd
              omega
            have heq_le : eqCnt z1 z2 ≤ rootEdgesH2 (3 * p) (3 * q) S := by
              have hsub_eq : Finset.univ.filter (fun t : Fin (3 * (q - p)) =>
                    z1 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩) =
                    z2 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩)) ⊆
                  Finset.univ.filter (fun t : Fin (3 * (q - p)) =>
                    rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩ ∈ S) := by
                intro t ht
                rw [Finset.mem_filter] at ht ⊢
                refine ⟨Finset.mem_univ _, ?_⟩
                rw [← hS2, Finset.mem_filter]
                exact ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, ht.2⟩⟩
              have h1 := Finset.card_le_card hsub_eq
              have h2 : (Finset.univ.filter (fun t : Fin (3 * (q - p)) =>
                    rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩ ∈ S)).card =
                  rootEdgesH2 (3 * p) (3 * q) S := by
                rw [← card_roots_in_S (by omega : 0 < 3 * p) S]
                refine Finset.card_bij (fun t _ => (⟨t.val, by omega⟩ : Fin (3 * q - 3 * p))) ?_ ?_ ?_
                · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht
                · intro t1 _ t2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                · intro t ht
                  refine ⟨⟨t.val, by omega⟩, ?_, Fin.ext rfl⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht
              exact h1.trans_eq h2
            have hexp_ge : 3 * q + (3 * q - totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S) ≤
                (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card + (2 * (3 * (q - p)) - eqCnt z1 z2) := by
              dsimp only [totalEdgesH2]
              have hint_le : internalEdgesH2 (by omega : 0 < 3 * p) S ≤ 3 * p := by
                dsimp only [internalEdgesH2]
                exact (Finset.card_le_univ _).trans (by simp)
              have hroot_le : rootEdgesH2 (3 * p) (3 * q) S ≤ 3 * (q - p) := by
                rw [← card_roots_in_S (by omega : 0 < 3 * p) S]
                exact (Finset.card_le_univ _).trans (by simp; omega)
              omega
            exact pow_le_pow_of_le_one (unitInterval.nonneg pr) (unitInterval.le_one pr) hexp_ge
          have hF_le : (F_S.card : ℝ) ≤ (3 * p : ℝ) ^ S.card * (n : ℝ) ^ (3 * p - S.card) := by
            have h1 := card_overlap_fiber_le a z1 S
            have hn1_le : (n / 2) / S0 ≤ n := le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
            have h2 : F_S.card ≤ (3 * p) ^ S.card * n ^ (3 * p - S.card) :=
              h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn1_le _))
            exact_mod_cast h2
          calc ∑ z2 ∈ F_S, (pr : ℝ) ^ ((cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card + (2 * (3 * (q - p)) - eqCnt z1 z2))
            _ ≤ ∑ _z2 ∈ F_S, (pr : ℝ) ^ (3 * q + (3 * q - totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S)) :=
                Finset.sum_le_sum hterm_le
            _ = (F_S.card : ℝ) * (pr : ℝ) ^ (3 * q + (3 * q - totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S)) := by simp
            _ ≤ _ := mul_le_mul_of_nonneg_right hF_le (by positivity)
  -- Now finish: `|I_a| * pr^(3*q) ≤ n^(3*p) * n^(-3*p) = 1`, and for each `S`, `overlap_weight_le`!
  have hI_prQ : (I_a.card : ℝ) * (pr : ℝ) ^ (3 * q) ≤ 1 := by
    have hI_le : (I_a.card : ℝ) ≤ (n : ℝ) ^ (3 * p) := by
      have h1 : I_a.card ≤ n ^ (3 * p) :=
        (card_injPoolTuples_le p n S0 a).trans
          (Nat.pow_le_pow_left (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)) _)
      exact_mod_cast h1
    have hprQ : (pr : ℝ) ^ (3 * q) = ((n : ℝ) ^ (3 * p))⁻¹ := by
      rw [hpr, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (n : ℝ) (3 * p), ← Real.rpow_neg hn_pos.le]
      congr 1; push_cast; field_simp [hq_pos.ne']
    rw [hprQ]
    exact (mul_le_mul_of_nonneg_right hI_le (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  have hinner : ∀ S ∈ properNonempty,
      ((3 * p : ℝ) ^ S.card * (n : ℝ) ^ (3 * p - S.card)) *
        (pr : ℝ) ^ (3 * q - totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S) ≤
      (3 * p : ℝ) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by
    intro S hS
    rcases (Finset.mem_filter.mp hS).2 with ⟨hSne, hSprop⟩
    have how := overlap_weight_le hp hpq hn pr hpr S hSne hSprop le_rfl
    have hS_le : S.card ≤ 3 * p := by simpa using Finset.card_le_univ S
    have hP_ge1 : (1 : ℝ) ≤ (3 * p : ℝ) := by exact_mod_cast (show 1 ≤ 3 * p by omega)
    have hpow : (3 * p : ℝ) ^ S.card ≤ (3 * p : ℝ) ^ (3 * p) := pow_le_pow_right₀ hP_ge1 hS_le
    calc ((3 * p : ℝ) ^ S.card * (n : ℝ) ^ (3 * p - S.card)) *
          (pr : ℝ) ^ (3 * q - totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S)
      _ = (3 * p : ℝ) ^ S.card * ((n : ℝ) ^ (3 * p - S.card) *
          (pr : ℝ) ^ (3 * q - totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S)) := by ring
      _ ≤ (3 * p : ℝ) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) :=
          mul_le_mul hpow how (by positivity) (by positivity)
  have hcard_pn : (properNonempty.card : ℝ) ≤ (2 : ℝ) ^ (3 * p) := by
    have h1 : properNonempty.card ≤ (Finset.univ : Finset (Finset (Fin (3 * p)))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    have h2 : (Finset.univ : Finset (Finset (Fin (3 * p)))).card = 2 ^ (3 * p) := by
      simp [Fintype.card_finset, Fintype.card_fin]
    exact_mod_cast (h1.trans_eq h2)
  calc ∑ zz ∈ Pairs, (pr : ℝ) ^ ((cycEdgesH2 hp zz.1 ∪ cycEdgesH2 hp zz.2).card +
          (2 * (3 * (q - p)) - eqCnt zz.1 zz.2))
    _ ≤ ∑ z1 ∈ I_a, ∑ S ∈ properNonempty,
          ((3 * p : ℝ) ^ S.card * (n : ℝ) ^ (3 * p - S.card)) *
            (pr : ℝ) ^ (3 * q + (3 * q - totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S)) := hsum_le
    _ = (I_a.card : ℝ) * (pr : ℝ) ^ (3 * q) *
          ∑ S ∈ properNonempty, ((3 * p : ℝ) ^ S.card * (n : ℝ) ^ (3 * p - S.card)) *
            (pr : ℝ) ^ (3 * q - totalEdgesH2 (by omega : 0 < 3 * p) (3 * q) S) := by
        simp only [pow_add, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.mul_sum]; ring_nf
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S _ => by ring)
    _ ≤ 1 * ∑ _S ∈ properNonempty, ((3 * p : ℝ) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) :=
        mul_le_mul hI_prQ (Finset.sum_le_sum hinner)
          (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num)
    _ = (properNonempty.card : ℝ) * ((3 * p : ℝ) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) := by simp
    _ ≤ (2 : ℝ) ^ (3 * p) * ((3 * p : ℝ) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_pn (by positivity)
    _ = ((2 * (3 * p) : ℝ) ^ (3 * p)) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by
        rw [mul_pow (2 : ℝ) (3 * p : ℝ)]; ring

/-- Chebyshev bound for `|cycInPool hp a|` inside `W_a`. -/
lemma prob_cycInPool_small_le {p q n S0 : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (hS0 : 1 ≤ S0) (hn_big : 8 * S0 * (3 * p) ≤ n)
    (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-(p : ℝ) / (q : ℝ))) (a : Fin S0) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G | ((cycInPool hp a (edgeFinset n G ∩ allPoolIntEdges n S0)).card : ℝ) <
        ((injPoolTuples p n S0 a).card : ℝ) * (pr : ℝ) ^ (3 * p) / 2} ≤
    4 * ((Nat.factorial (3 * p) : ℝ) + (2 * (3 * p) : ℝ) ^ (3 * p)) *
      (8 * (S0 : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by
  have hn : 1 ≤ n := by
    have : 1 ≤ S0 * p := Nat.mul_pos hS0 (by omega)
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hpr_nn : (0 : ℝ) ≤ (pr : ℝ) := unitInterval.nonneg pr
  have hpr_pos : (0 : ℝ) < (pr : ℝ) := by rw [hpr]; positivity
  set n1 := (n / 2) / S0
  have hn1_ge : 2 * (3 * p) ≤ n1 := by
    have h1 : 2 * (3 * p) * S0 ≤ n / 2 := by
      have hdiv := Nat.div_add_mod n 2
      have hmod := Nat.mod_lt n (by norm_num : 0 < 2)
      nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
  have hn1_ge_n4 : (n : ℝ) / (4 * (S0 : ℝ)) ≤ (n1 : ℝ) := by
    have h1 : n / 2 < (n1 + 1) * S0 := by
      have hdiv := Nat.lt_div_mul_add (a := n / 2) (b := S0) (by omega)
      rw [add_mul, one_mul]
      exact hdiv
    have h2 : n ≤ 2 * (n / 2) + 1 := by omega
    have h3 : 4 * S0 * n1 ≥ n := by
      have hle : n1 + 1 ≤ 2 * n1 := by omega
      have hlt : n / 2 < 2 * n1 * S0 := by nlinarith
      nlinarith
    have hS0_pos : (0 : ℝ) < (S0 : ℝ) := by exact_mod_cast hS0
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (S0 : ℝ))]
    have h3r : (n : ℝ) ≤ 4 * (S0 : ℝ) * (n1 : ℝ) := by exact_mod_cast h3
    linarith only [h3r]
  let I_a := injPoolTuples p n S0 a
  let f (G : SimpleGraph (Fin n)) : ℝ :=
    ((cycInPool hp a (edgeFinset n G ∩ allPoolIntEdges n S0)).card : ℝ)
  set μ : ℝ := (I_a.card : ℝ) * (pr : ℝ) ^ (3 * p)
  have hI_ge : ((n : ℝ) / (8 * (S0 : ℝ))) ^ (3 * p) ≤ (I_a.card : ℝ) := by
    have h1 := card_injPoolTuples_ge p n S0 a hn1_ge
    refine (pow_le_pow_left₀ (by positivity) ?_ (3 * p)).trans h1
    have hS0_pos : (0 : ℝ) < (S0 : ℝ) := by exact_mod_cast hS0
    have : (n : ℝ) / (8 * (S0 : ℝ)) = ((n : ℝ) / (4 * (S0 : ℝ))) / 2 := by ring
    rw [this]; exact div_le_div_of_nonneg_right hn1_ge_n4 (by norm_num)
  have hI_pos : (0 : ℝ) < (I_a.card : ℝ) := lt_of_lt_of_le (by positivity) hI_ge
  have hμ_pos : 0 < μ := mul_pos hI_pos (pow_pos hpr_pos _)
  have hmem_cyc : ∀ G (z : Fin (3 * p) → Fin n), z ∈ I_a →
      (z ∈ cycInPool hp a (edgeFinset n G ∩ allPoolIntEdges n S0) ↔ cycEdgesH2 hp z ⊆ edgeFinset n G) := by
    intro G z hz
    simp only [cycInPool, Finset.mem_filter, Finset.subset_inter_iff]
    have hsub_int : cycEdgesH2 hp z ⊆ allPoolIntEdges n S0 :=
      (cycEdgesH2_subset_poolIntEdges hp hz).trans
        (Finset.subset_biUnion_of_mem (u := poolIntEdges n S0) (Finset.mem_univ a))
    exact ⟨fun h => h.2.1, fun h => ⟨hz, h, hsub_int⟩⟩
  have hf_eq : ∀ G, f G = ∑ z ∈ I_a, if cycEdgesH2 hp z ⊆ edgeFinset n G then (1 : ℝ) else 0 := by
    intro G
    dsimp only [f]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext z; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, (hmem_cyc G z (Finset.mem_filter.mp h).1).mp h⟩,
      fun ⟨h1, h2⟩ => (hmem_cyc G z h1).mpr h2⟩
  have hEf : gExp n pr f = μ := by
    have hfg : gExp n pr f = gExp n pr (fun G => ∑ z ∈ I_a, if cycEdgesH2 hp z ⊆ edgeFinset n G then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl (fun G _ => by rw [hf_eq G])
    rw [hfg, gExp_sum]
    have hterm : ∀ z ∈ I_a,
        gExp n pr (fun G => if cycEdgesH2 hp z ⊆ edgeFinset n G then (1 : ℝ) else 0) = (pr : ℝ) ^ (3 * p) := by
      intro z hz
      have h1 := gExp_indicator_pred n pr (fun G => cycEdgesH2 hp z ⊆ edgeFinset n G)
      rw [h1, binomialRandom_real_all_edges n pr _
        ((cycEdgesH2_subset_poolIntEdges hp hz).trans (Finset.filter_subset _ _)),
        card_cycEdgesH2 hp (Finset.mem_filter.mp hz).2.1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  -- Compute variance upper bound `gExp (f^2) - μ^2`
  have hEf2 : gExp n pr (fun G => (f G) ^ 2) - μ ^ 2 ≤
      (Nat.factorial (3 * p) : ℝ) * μ +
      (I_a.card : ℝ) * (2 : ℝ) ^ (3 * p) * (3 * p : ℝ) ^ (3 * p) *
        (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1) := by
    -- Expand `f(G)^2` as sum over `z1, z2 ∈ I_a`
    have hsq : ∀ G, (f G) ^ 2 =
        ∑ z1 ∈ I_a, ∑ z2 ∈ I_a,
          if (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2) ⊆ edgeFinset n G then (1 : ℝ) else 0 := by
      intro G
      rw [hf_eq G, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun z1 _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z2 _ => ?_)
      simp only [Finset.union_subset_iff]
      split_ifs <;> simp_all
    simp_rw [hsq]
    rw [gExp_sum]
    have hinner_exp : ∀ z1 ∈ I_a,
        gExp n pr (fun G => ∑ z2 ∈ I_a,
          if (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2) ⊆ edgeFinset n G then (1 : ℝ) else 0) =
        ∑ z2 ∈ I_a, (pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card := by
      intro z1 hz1
      rw [gExp_sum]
      refine Finset.sum_congr rfl (fun z2 hz2 => ?_)
      have h1 := gExp_indicator_pred n pr (fun G => (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2) ⊆ edgeFinset n G)
      rw [h1, binomialRandom_real_all_edges n pr _ (Finset.union_subset
        ((cycEdgesH2_subset_poolIntEdges hp hz1).trans (Finset.filter_subset _ _))
        ((cycEdgesH2_subset_poolIntEdges hp hz2).trans (Finset.filter_subset _ _)))]
    rw [Finset.sum_congr rfl hinner_exp]
    have hμ2 : μ ^ 2 = ∑ _z1 ∈ I_a, ∑ _z2 ∈ I_a, (pr : ℝ) ^ (2 * (3 * p)) := by
      simp only [Finset.sum_const, nsmul_eq_mul, μ, mul_pow, ← pow_mul, mul_comm (3 * p) 2]; ring
    rw [hμ2, ← Finset.sum_sub_distrib]
    have hsub_z1 : ∀ z1 ∈ I_a,
        (∑ z2 ∈ I_a, (pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card) -
          (∑ _z2 ∈ I_a, (pr : ℝ) ^ (2 * (3 * p))) ≤
        (Nat.factorial (3 * p) : ℝ) * (pr : ℝ) ^ (3 * p) +
        (2 : ℝ) ^ (3 * p) * (3 * p : ℝ) ^ (3 * p) * (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1) := by
      intro z1 hz1
      rw [← Finset.sum_sub_distrib]
      have hinj1 : Function.Injective z1 := (Finset.mem_filter.mp hz1).2.1
      -- Split `z2 ∈ I_a` into: (a) edge-disjoint (diff = 0), (b) same range (`S = univ`), (c) proper overlap (`S.card ≥ 1, S ≠ univ`)
      let Same := I_a.filter (fun z2 => ∀ j, z2 j ∈ Finset.univ.image z1)
      let PropOv := I_a.filter (fun z2 =>
        (∃ j, z2 j ∈ Finset.univ.image z1) ∧ ∃ j, z2 j ∉ Finset.univ.image z1)
      have hterm_zero : ∀ z2 ∈ I_a, z2 ∉ Same → z2 ∉ PropOv →
          (pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card - (pr : ℝ) ^ (2 * (3 * p)) = 0 := by
        intro z2 hz2 hns hnp
        have hno : ∀ j, z2 j ∉ Finset.univ.image z1 := by
          intro j hj
          by_cases hall : ∀ k, z2 k ∈ Finset.univ.image z1
          · exact hns (Finset.mem_filter.mpr ⟨hz2, hall⟩)
          · push Not at hall
            exact hnp (Finset.mem_filter.mpr ⟨hz2, ⟨j, hj⟩, hall⟩)
        have hdisj : Disjoint (cycEdgesH2 hp z1) (cycEdgesH2 hp z2) := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          rcases Finset.mem_image.mp he1 with ⟨j1, _, rfl⟩
          rcases Finset.mem_image.mp he2 with ⟨j2, _, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hno j2 (Finset.mem_image.mpr ⟨j1, Finset.mem_univ _, h1.symm⟩)
          · exact hno j2 (Finset.mem_image.mpr ⟨cycNext (by omega : 0 < 3 * p) j1, Finset.mem_univ _, h1.symm⟩)
        have hcard : (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card = 2 * (3 * p) := by
          rw [Finset.card_union_of_disjoint hdisj, card_cycEdgesH2 hp hinj1,
            card_cycEdgesH2 hp (Finset.mem_filter.mp hz2).2.1]
          ring
        rw [hcard, sub_self]
      have hle_split :
          ∑ z2 ∈ I_a, ((pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card - (pr : ℝ) ^ (2 * (3 * p))) ≤
          (∑ z2 ∈ Same, (pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card) +
          (∑ z2 ∈ PropOv, (pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card) := by
        have hsub_u : ∀ z2 ∈ I_a, z2 ∉ Same ∪ PropOv →
            (pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card - (pr : ℝ) ^ (2 * (3 * p)) = 0 := by
          intro z2 hz2 hnu
          rw [Finset.mem_union, not_or] at hnu
          exact hterm_zero z2 hz2 hnu.1 hnu.2
        rw [← Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) hsub_u]
        have hdisj_sp : Disjoint Same PropOv := by
          rw [Finset.disjoint_left]; intro z2 h1 h2
          rcases (Finset.mem_filter.mp h2).2.2 with ⟨j, hj⟩
          exact hj ((Finset.mem_filter.mp h1).2 j)
        rw [Finset.sum_union hdisj_sp]
        apply add_le_add <;> apply Finset.sum_le_sum <;> intro z2 _ <;> linarith [pow_nonneg hpr_nn (2 * (3 * p))]
      -- Bound `Same` sum ≤ `P! * pr^P`
      have hSame_le : ∑ z2 ∈ Same, (pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card ≤
          (Nat.factorial (3 * p) : ℝ) * (pr : ℝ) ^ (3 * p) := by
        have hterm : ∀ z2 ∈ Same, (pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card ≤ (pr : ℝ) ^ (3 * p) := by
          intro z2 _
          have hge : 3 * p ≤ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card := by
            rw [← card_cycEdgesH2 hp hinj1]
            exact Finset.card_le_card Finset.subset_union_left
          exact pow_le_pow_of_le_one (unitInterval.nonneg pr) (unitInterval.le_one pr) hge
        have hcard : (Same.card : ℝ) ≤ (Nat.factorial (3 * p) : ℝ) := by
          exact_mod_cast card_same_range_le z1 Same (fun z2 hz2 =>
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1).2.1, (Finset.mem_filter.mp hz2).2⟩)
        calc ∑ z2 ∈ Same, (pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card
          _ ≤ ∑ _z2 ∈ Same, (pr : ℝ) ^ (3 * p) := Finset.sum_le_sum hterm
          _ = (Same.card : ℝ) * (pr : ℝ) ^ (3 * p) := by simp
          _ ≤ (Nat.factorial (3 * p) : ℝ) * (pr : ℝ) ^ (3 * p) := mul_le_mul_of_nonneg_right hcard (by positivity)
      -- Bound `PropOv` sum ≤ `2^P * P^P * n^(P - 1) * pr^(2*P - 1)`
      have hProp_le : ∑ z2 ∈ PropOv, (pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card ≤
          (2 : ℝ) ^ (3 * p) * (3 * p : ℝ) ^ (3 * p) * (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1) := by
        let properNonempty : Finset (Finset (Fin (3 * p))) :=
          Finset.univ.filter (fun S => S.Nonempty ∧ S ≠ Finset.univ)
        have hpart : PropOv ⊆ properNonempty.biUnion (fun S =>
            I_a.filter (fun z2 => Finset.univ.filter (fun j => z2 j ∈ Finset.univ.image z1) = S)) := by
          intro z2 hz2
          rcases Finset.mem_filter.mp hz2 with ⟨hz2I, ⟨j1, hj1⟩, ⟨j2, hj2⟩⟩
          refine Finset.mem_biUnion.mpr ⟨Finset.univ.filter (fun j => z2 j ∈ Finset.univ.image z1), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩⟩, ?_⟩
            intro hall
            have : j2 ∈ Finset.univ.filter (fun j => z2 j ∈ Finset.univ.image z1) := by
              rw [hall]; exact Finset.mem_univ _
            exact hj2 (Finset.mem_filter.mp this).2
          · exact Finset.mem_filter.mpr ⟨hz2I, rfl⟩
        have hdisj_fib : Set.PairwiseDisjoint (properNonempty : Set (Finset (Fin (3 * p))))
            (fun S => I_a.filter (fun z2 => Finset.univ.filter (fun j => z2 j ∈ Finset.univ.image z1) = S)) := by
          intro S1 _ S2 _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro z2 h1 h2; rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
        have hfib : ∀ S ∈ properNonempty,
            ∑ z2 ∈ I_a.filter (fun z2 => Finset.univ.filter (fun j => z2 j ∈ Finset.univ.image z1) = S),
              (pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card ≤
            (3 * p : ℝ) ^ (3 * p) * (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1) := by
          intro S hS
          rcases (Finset.mem_filter.mp hS).2 with ⟨hSne, hSprop⟩
          have hS_ge1 : 1 ≤ S.card := Finset.one_le_card.mpr hSne
          have hS_le : S.card ≤ 3 * p := by simpa using Finset.card_le_univ S
          have hint_le := internalEdgesH2_le_sub_one (by omega : 0 < 3 * p) S hSne hSprop
          set F_S := I_a.filter (fun z2 => Finset.univ.filter (fun j => z2 j ∈ Finset.univ.image z1) = S)
          have hpr_bound : ∀ z2 ∈ F_S,
              (pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card ≤
              (pr : ℝ) ^ (2 * (3 * p) - (S.card - 1)) := by
            intro z2 hz2
            rcases Finset.mem_filter.mp hz2 with ⟨hz2I, hS2⟩
            have hu : (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card =
                (cycEdgesH2 hp z1).card + (cycEdgesH2 hp z2 \ cycEdgesH2 hp z1).card := by
              rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
            have hsd := card_sdiff_cycEdgesH2_ge hp (Finset.mem_filter.mp hz2I).2.1 (z1 := z1)
            rw [hS2] at hsd
            have hge : 2 * (3 * p) - (S.card - 1) ≤ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card := by
              rw [hu, card_cycEdgesH2 hp hinj1]; omega
            exact pow_le_pow_of_le_one (unitInterval.nonneg pr) (unitInterval.le_one pr) hge
          have hF_le : (F_S.card : ℝ) ≤ (3 * p : ℝ) ^ (3 * p) * (n : ℝ) ^ (3 * p - S.card) := by
            have h1 := card_overlap_fiber_le a z1 S
            have hn1_le : (n / 2) / S0 ≤ n := le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
            have h2 : F_S.card ≤ (3 * p) ^ (3 * p) * n ^ (3 * p - S.card) :=
              h1.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hS_le) (Nat.pow_le_pow_left hn1_le _))
            exact_mod_cast h2
          -- Key: `n^(P - |S|) * pr^(2*P - (|S| - 1)) = n^(P - 1) * pr^(2*P - 1) * (n * pr)^(-(|S| - 1))`
          -- Wait: since `n * pr = n^(1 - p/q) ≥ 1`, `(n * pr)^(-(|S|-1)) ≤ 1`!
          have hnpr_ge1 : (1 : ℝ) ≤ (n : ℝ) * (pr : ℝ) := by
            rw [hpr]
            have h1 : (n : ℝ) * (n : ℝ) ^ (-(p : ℝ) / (q : ℝ)) = (n : ℝ) ^ (1 + -(p : ℝ) / (q : ℝ)) := by
              rw [Real.rpow_add hn_pos, Real.rpow_one]
            rw [h1]
            apply Real.one_le_rpow (by exact_mod_cast hn)
            have h1' : (p : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast hpq.le)
            have h2' : -(p : ℝ) / (q : ℝ) = -((p : ℝ) / (q : ℝ)) := neg_div _ _
            linarith
          have hpow_le : (n : ℝ) ^ (3 * p - S.card) * (pr : ℝ) ^ (2 * (3 * p) - (S.card - 1)) ≤
              (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1) := by
            have hsplit_n : (n : ℝ) ^ (3 * p - 1) = (n : ℝ) ^ (3 * p - S.card) * (n : ℝ) ^ (S.card - 1) := by
              rw [← pow_add]; congr 1; omega
            have hsplit_p : (pr : ℝ) ^ (2 * (3 * p) - (S.card - 1)) * (pr : ℝ) ^ (S.card - 1) =
                (pr : ℝ) ^ (2 * (3 * p)) := by
              rw [← pow_add]; congr 1; omega
            have hmul_ge : (1 : ℝ) ≤ ((n : ℝ) * (pr : ℝ)) ^ (S.card - 1) := one_le_pow₀ hnpr_ge1
            have h1 : (n : ℝ) ^ (3 * p - S.card) * (pr : ℝ) ^ (2 * (3 * p) - (S.card - 1)) * 1 ≤
                (n : ℝ) ^ (3 * p - S.card) * (pr : ℝ) ^ (2 * (3 * p) - (S.card - 1)) *
                  ((n : ℝ) * (pr : ℝ)) ^ (S.card - 1) :=
              mul_le_mul_of_nonneg_left hmul_ge (by positivity)
            have h2 : (n : ℝ) ^ (3 * p - S.card) * (pr : ℝ) ^ (2 * (3 * p) - (S.card - 1)) *
                  ((n : ℝ) * (pr : ℝ)) ^ (S.card - 1) =
                (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p)) := by
              rw [mul_pow, hsplit_n]
              calc (n : ℝ) ^ (3 * p - S.card) * (pr : ℝ) ^ (2 * (3 * p) - (S.card - 1)) *
                    ((n : ℝ) ^ (S.card - 1) * (pr : ℝ) ^ (S.card - 1))
                _ = ((n : ℝ) ^ (3 * p - S.card) * (n : ℝ) ^ (S.card - 1)) *
                    ((pr : ℝ) ^ (2 * (3 * p) - (S.card - 1)) * (pr : ℝ) ^ (S.card - 1)) := by ring
                _ = _ := by rw [hsplit_p]
            have hpr_step : (pr : ℝ) ^ (2 * (3 * p)) ≤ (pr : ℝ) ^ (2 * (3 * p) - 1) :=
              pow_le_pow_of_le_one (unitInterval.nonneg pr) (unitInterval.le_one pr) (by omega)
            calc (n : ℝ) ^ (3 * p - S.card) * (pr : ℝ) ^ (2 * (3 * p) - (S.card - 1))
              _ ≤ (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p)) := by linarith only [h1, h2]
              _ ≤ (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1) :=
                  mul_le_mul_of_nonneg_left hpr_step (by positivity)
          calc ∑ z2 ∈ F_S, (pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card
            _ ≤ ∑ _z2 ∈ F_S, (pr : ℝ) ^ (2 * (3 * p) - (S.card - 1)) := Finset.sum_le_sum hpr_bound
            _ = (F_S.card : ℝ) * (pr : ℝ) ^ (2 * (3 * p) - (S.card - 1)) := by simp
            _ ≤ ((3 * p : ℝ) ^ (3 * p) * (n : ℝ) ^ (3 * p - S.card)) * (pr : ℝ) ^ (2 * (3 * p) - (S.card - 1)) :=
                mul_le_mul_of_nonneg_right hF_le (by positivity)
            _ = (3 * p : ℝ) ^ (3 * p) * ((n : ℝ) ^ (3 * p - S.card) * (pr : ℝ) ^ (2 * (3 * p) - (S.card - 1))) := by ring
            _ ≤ (3 * p : ℝ) ^ (3 * p) * ((n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1)) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = (3 * p : ℝ) ^ (3 * p) * (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1) := by ring
        have hcard_pn : (properNonempty.card : ℝ) ≤ (2 : ℝ) ^ (3 * p) := by
          have h1 : properNonempty.card ≤ (Finset.univ : Finset (Finset (Fin (3 * p)))).card :=
            Finset.card_le_card (Finset.subset_univ _)
          have h2 : (Finset.univ : Finset (Finset (Fin (3 * p)))).card = 2 ^ (3 * p) := by
            simp [Fintype.card_finset, Fintype.card_fin]
          exact_mod_cast (h1.trans_eq h2)
        calc ∑ z2 ∈ PropOv, (pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card
          _ ≤ ∑ S ∈ properNonempty,
                ∑ z2 ∈ I_a.filter (fun z2 => Finset.univ.filter (fun j => z2 j ∈ Finset.univ.image z1) = S),
                  (pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card := by
              rw [← Finset.sum_biUnion hdisj_fib]
              exact Finset.sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ => by positivity)
          _ ≤ ∑ _S ∈ properNonempty,
                ((3 * p : ℝ) ^ (3 * p) * (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1)) :=
              Finset.sum_le_sum hfib
          _ = (properNonempty.card : ℝ) *
                ((3 * p : ℝ) ^ (3 * p) * (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1)) := by simp
          _ ≤ (2 : ℝ) ^ (3 * p) *
                ((3 * p : ℝ) ^ (3 * p) * (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1)) :=
              mul_le_mul_of_nonneg_right hcard_pn (by positivity)
          _ = (2 : ℝ) ^ (3 * p) * (3 * p : ℝ) ^ (3 * p) * (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1) := by ring
      linarith only [hle_split, hSame_le, hProp_le]
    calc ∑ z1 ∈ I_a, ((∑ z2 ∈ I_a, (pr : ℝ) ^ (cycEdgesH2 hp z1 ∪ cycEdgesH2 hp z2).card) -
            (∑ _z2 ∈ I_a, (pr : ℝ) ^ (2 * (3 * p))))
      _ ≤ ∑ _z1 ∈ I_a, ((Nat.factorial (3 * p) : ℝ) * (pr : ℝ) ^ (3 * p) +
            (2 : ℝ) ^ (3 * p) * (3 * p : ℝ) ^ (3 * p) * (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1)) :=
          Finset.sum_le_sum hsub_z1
      _ = (Nat.factorial (3 * p) : ℝ) * μ +
          (I_a.card : ℝ) * (2 : ℝ) ^ (3 * p) * (3 * p : ℝ) ^ (3 * p) *
            (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1) := by
          simp only [Finset.sum_const, nsmul_eq_mul, μ]; ring
  -- Now apply `gExp_chebyshev_lower` and simplify `4 * Var / μ^2`!
  have hcheb := gExp_chebyshev_lower n pr f hμ_pos hEf
  -- Term 1: `P! / μ ≤ P! * (8 * S0)^P / n` (since `μ ≥ (n / (8*S0))^P * pr^P ≥ (8*S0)^(-P) * n`!)
  have hμ_ge : (n : ℝ) / (8 * (S0 : ℝ)) ^ (3 * p) ≤ μ := by
    have h1 : (n : ℝ) / (8 * (S0 : ℝ)) ^ (3 * p) =
        ((n : ℝ) / (8 * (S0 : ℝ))) ^ (3 * p) * ((n : ℝ) ^ (3 * p - 1))⁻¹ := by
      rw [div_pow]
      have hsplit : (n : ℝ) ^ (3 * p) = (n : ℝ) * (n : ℝ) ^ (3 * p - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hsplit]
      have hpos : (n : ℝ) ^ (3 * p - 1) ≠ 0 := by positivity
      field_simp [hpos]
    -- Show `(n^(P - 1))⁻¹ ≤ pr^P = n^(-3*p^2/q)`, i.e., `3*p^2/q ≤ 3*p - 1`!
    have hprP_ge : ((n : ℝ) ^ (3 * p - 1))⁻¹ ≤ (pr : ℝ) ^ (3 * p) := by
      rw [hpr, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (n : ℝ) (3 * p - 1), ← Real.rpow_neg hn_pos.le]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      -- Need `-(3 * p - 1) ≤ -(p / q) * (3 * p)`, i.e., `3 * p^2 ≤ (3 * p - 1) * q`!
      have hnat : 3 * p * p ≤ (3 * p - 1) * q := by
        have hq_ge : p + 1 ≤ q := hpq
        have : (3 * p - 1) * (p + 1) ≤ (3 * p - 1) * q := Nat.mul_le_mul_left _ hq_ge
        have : 3 * p * p ≤ (3 * p - 1) * (p + 1) := by
          have : 1 ≤ 3 * p := by omega
          zify [this]
          nlinarith only [hp]
        omega
      have hreal : (3 * p : ℝ) * (p : ℝ) ≤ ((3 * p - 1 : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast hnat
      have hrew : -(p : ℝ) / (q : ℝ) * ((3 * p : ℕ) : ℝ) = -((3 * p : ℝ) * (p : ℝ) / (q : ℝ)) := by
        push_cast; ring
      rw [hrew, neg_le_neg_iff, div_le_iff₀ hq_pos]
      exact hreal
    rw [h1]
    exact mul_le_mul hI_ge hprP_ge (by positivity) (by positivity)
  have hinv_le : ((n : ℝ))⁻¹ ≤ (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by
    rw [← Real.rpow_neg_one (n : ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    have h1 : (1 : ℝ) ≤ 3 * (q : ℝ) := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      linarith
    have h2 : (1 : ℝ) / (3 * (q : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr h1
    have h3 : -(1 : ℝ) / (3 * (q : ℝ)) = -((1 : ℝ) / (3 * (q : ℝ))) := neg_div _ _
    linarith
  have ht1 : (Nat.factorial (3 * p) : ℝ) * μ / μ ^ 2 ≤
      (Nat.factorial (3 * p) : ℝ) * (8 * (S0 : ℝ)) ^ (3 * p) *
        (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by
    have h1 : (Nat.factorial (3 * p) : ℝ) * μ / μ ^ 2 = (Nat.factorial (3 * p) : ℝ) / μ := by
      field_simp [hμ_pos.ne']
    have hstep1 : (Nat.factorial (3 * p) : ℝ) / μ ≤
        (Nat.factorial (3 * p) : ℝ) * (8 * (S0 : ℝ)) ^ (3 * p) / (n : ℝ) := by
      rw [div_le_div_iff₀ hμ_pos hn_pos]
      have h2 := mul_le_mul_of_nonneg_right hμ_ge (show (0 : ℝ) ≤ (8 * (S0 : ℝ)) ^ (3 * p) by positivity)
      have hpos8 : (8 * (S0 : ℝ)) ^ (3 * p) ≠ 0 := by
        have : (0 : ℝ) < (S0 : ℝ) := by exact_mod_cast hS0
        positivity
      rw [div_mul_cancel₀ _ hpos8] at h2
      calc (Nat.factorial (3 * p) : ℝ) * (n : ℝ)
        _ ≤ (Nat.factorial (3 * p) : ℝ) * (μ * (8 * (S0 : ℝ)) ^ (3 * p)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (Nat.factorial (3 * p) : ℝ) * (8 * (S0 : ℝ)) ^ (3 * p) * μ := by ring
    rw [h1]
    calc (Nat.factorial (3 * p) : ℝ) / μ
      _ ≤ (Nat.factorial (3 * p) : ℝ) * (8 * (S0 : ℝ)) ^ (3 * p) / (n : ℝ) := hstep1
      _ = (Nat.factorial (3 * p) : ℝ) * (8 * (S0 : ℝ)) ^ (3 * p) * ((n : ℝ))⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ (Nat.factorial (3 * p) : ℝ) * (8 * (S0 : ℝ)) ^ (3 * p) *
            (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
  have ht2 : (I_a.card : ℝ) * (2 : ℝ) ^ (3 * p) * (3 * p : ℝ) ^ (3 * p) *
        (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1) / μ ^ 2 ≤
      (2 * (3 * p) : ℝ) ^ (3 * p) * (8 * (S0 : ℝ)) ^ (3 * p) *
        (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by
    have hsimp : (I_a.card : ℝ) * (2 : ℝ) ^ (3 * p) * (3 * p : ℝ) ^ (3 * p) *
          (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1) / μ ^ 2 =
        (2 * (3 * p) : ℝ) ^ (3 * p) * ((n : ℝ) ^ (3 * p - 1) / ((I_a.card : ℝ) * (pr : ℝ))) := by
      dsimp only [μ]
      rw [mul_pow (I_a.card : ℝ), mul_pow (2 : ℝ) (3 * p : ℝ)]
      have h1 : ((pr : ℝ) ^ (3 * p)) ^ 2 = (pr : ℝ) ^ (2 * (3 * p) - 1) * (pr : ℝ) := by
        rw [← pow_mul, ← pow_succ]; congr 1; omega
      rw [h1]
      have hp1 : (pr : ℝ) ^ (2 * (3 * p) - 1) ≠ 0 := by positivity
      field_simp [hI_pos.ne', hpr_pos.ne', hp1]
    rw [hsimp]
    have hfrac : (n : ℝ) ^ (3 * p - 1) / ((I_a.card : ℝ) * (pr : ℝ)) ≤
        (8 * (S0 : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by
      have h1 : (n : ℝ) ^ (3 * p - 1) / ((I_a.card : ℝ) * (pr : ℝ)) ≤
          (n : ℝ) ^ (3 * p - 1) / (((n : ℝ) / (8 * (S0 : ℝ))) ^ (3 * p) * (pr : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity)
          (mul_pos (pow_pos (div_pos hn_pos (mul_pos (by norm_num) (by exact_mod_cast hS0))) _) hpr_pos)
          (mul_le_mul_of_nonneg_right hI_ge hpr_pos.le)
      have h2 : (n : ℝ) ^ (3 * p - 1) / (((n : ℝ) / (8 * (S0 : ℝ))) ^ (3 * p) * (pr : ℝ)) =
          (8 * (S0 : ℝ)) ^ (3 * p) * ((n : ℝ) * (pr : ℝ))⁻¹ := by
        rw [div_pow]
        have hsplit : (n : ℝ) ^ (3 * p) = (n : ℝ) ^ (3 * p - 1) * (n : ℝ) := by
          rw [← pow_succ]; congr 1; omega
        rw [hsplit]
        have hpos8 : (8 * (S0 : ℝ)) ^ (3 * p) ≠ 0 := by
          have : (0 : ℝ) < (S0 : ℝ) := by exact_mod_cast hS0
          positivity
        have hposn : (n : ℝ) ^ (3 * p - 1) ≠ 0 := by positivity
        field_simp [hpos8, hposn, hn_pos.ne', hpr_pos.ne']
      have h3 : ((n : ℝ) * (pr : ℝ))⁻¹ ≤ (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by
        have hnp : (n : ℝ) * (pr : ℝ) = (n : ℝ) ^ (1 + -(p : ℝ) / (q : ℝ)) := by
          rw [hpr, Real.rpow_add hn_pos, Real.rpow_one]
        rw [hnp, ← Real.rpow_neg hn_pos.le]
        apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
        have hdiff : (1 : ℝ) / (q : ℝ) ≤ 1 + -(p : ℝ) / (q : ℝ) := by
          have h1' : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hpq
          have hrew : (1 : ℝ) + -(p : ℝ) / (q : ℝ) = ((q : ℝ) - (p : ℝ)) / (q : ℝ) := by
            field_simp [hq_pos.ne']; ring
          rw [hrew]
          exact div_le_div_of_nonneg_right (by linarith) hq_pos.le
        have hthird : (1 : ℝ) / (3 * (q : ℝ)) ≤ (1 : ℝ) / (q : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hq_pos (by linarith)
        have hneg : -(1 : ℝ) / (3 * (q : ℝ)) = -((1 : ℝ) / (3 * (q : ℝ))) := neg_div _ _
        linarith
      calc (n : ℝ) ^ (3 * p - 1) / ((I_a.card : ℝ) * (pr : ℝ))
        _ ≤ (8 * (S0 : ℝ)) ^ (3 * p) * ((n : ℝ) * (pr : ℝ))⁻¹ := by rw [← h2]; exact h1
        _ ≤ (8 * (S0 : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    calc (2 * (3 * p) : ℝ) ^ (3 * p) * ((n : ℝ) ^ (3 * p - 1) / ((I_a.card : ℝ) * (pr : ℝ)))
      _ ≤ (2 * (3 * p) : ℝ) ^ (3 * p) *
            ((8 * (S0 : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (2 * (3 * p) : ℝ) ^ (3 * p) * (8 * (S0 : ℝ)) ^ (3 * p) *
            (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by ring
  calc (SimpleGraph.binomialRandom (Fin n) pr).real
        {G | ((cycInPool hp a (edgeFinset n G ∩ allPoolIntEdges n S0)).card : ℝ) <
          ((injPoolTuples p n S0 a).card : ℝ) * (pr : ℝ) ^ (3 * p) / 2}
    _ ≤ 4 * (gExp n pr (fun G => (f G) ^ 2) - μ ^ 2) / μ ^ 2 := hcheb
    _ ≤ 4 * ((Nat.factorial (3 * p) : ℝ) * μ +
          (I_a.card : ℝ) * (2 : ℝ) ^ (3 * p) * (3 * p : ℝ) ^ (3 * p) *
            (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1)) / μ ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith only [hEf2]
    _ = 4 * ((Nat.factorial (3 * p) : ℝ) * μ / μ ^ 2 +
          (I_a.card : ℝ) * (2 : ℝ) ^ (3 * p) * (3 * p : ℝ) ^ (3 * p) *
            (n : ℝ) ^ (3 * p - 1) * (pr : ℝ) ^ (2 * (3 * p) - 1) / μ ^ 2) := by ring
    _ ≤ 4 * ((Nat.factorial (3 * p) : ℝ) * (8 * (S0 : ℝ)) ^ (3 * p) *
            (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) +
          (2 * (3 * p) : ℝ) ^ (3 * p) * (8 * (S0 : ℝ)) ^ (3 * p) *
            (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) := by linarith only [ht1, ht2]
    _ = 4 * ((Nat.factorial (3 * p) : ℝ) + (2 * (3 * p) : ℝ) ^ (3 * p)) *
          (8 * (S0 : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by ring

/-! ## Part 4: Paley–Zygmund Hit Probability and `prob_size_fail_h2_le` -/

lemma rootEdgesFinsetH2_subset_crossEdgesIA {p q n S0 : ℕ} (hp : 2 ≤ p)
    (i : Fin ((n - S0 * ((n / 2) / S0)) / (3 * (q - p)))) (a : Fin S0)
    {z : Fin (3 * p) → Fin n} (hz : z ∈ injPoolTuples p n S0 a) :
    rootEdgesFinsetH2 (q := q) hp (rootTupleH2 n S0 (3 * (q - p)) i) z ⊆
      crossEdgesIA n S0 (3 * (q - p)) i a := by
  have hzW : ∀ j, z j ∈ poolW n S0 a := (Finset.mem_filter.mp hz).2.2
  intro e he
  rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩
  rw [crossEdgesIA, Finset.mem_filter]
  refine ⟨?_, ⟨t, Sym2.mem_mk_left _ _⟩, ⟨z _, hzW _, Sym2.mem_mk_right _ _⟩⟩
  rw [mem_allEdges, Sym2.mk_isDiag_iff]
  exact (rootTupleH2_ne_poolW i t a (hzW _)).symm

lemma card_rootEdgesFinsetH2_pool {p q n S0 : ℕ} (hp : 2 ≤ p)
    (i : Fin ((n - S0 * ((n / 2) / S0)) / (3 * (q - p)))) (a : Fin S0)
    {z : Fin (3 * p) → Fin n} (hz : z ∈ injPoolTuples p n S0 a) :
    (rootEdgesFinsetH2 (q := q) hp (rootTupleH2 n S0 (3 * (q - p)) i) z).card = 3 * (q - p) := by
  have hzW : ∀ j, z j ∈ poolW n S0 a := (Finset.mem_filter.mp hz).2.2
  dsimp only [rootEdgesFinsetH2]
  rw [Finset.card_image_of_injective]
  · simp
  · intro t1 t2 heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact rootTupleH2_inj n S0 (3 * (q - p)) i h1
    · exact absurd h1.symm (rootTupleH2_ne_poolW i t1 a (hzW _))

lemma card_rootEdgesFinsetH2_union {p q n S0 : ℕ} (hp : 2 ≤ p)
    (i : Fin ((n - S0 * ((n / 2) / S0)) / (3 * (q - p)))) (a : Fin S0)
    {z1 z2 : Fin (3 * p) → Fin n} (hz1 : z1 ∈ injPoolTuples p n S0 a)
    (hz2 : z2 ∈ injPoolTuples p n S0 a) :
    (rootEdgesFinsetH2 (q := q) hp (rootTupleH2 n S0 (3 * (q - p)) i) z1 ∪
      rootEdgesFinsetH2 (q := q) hp (rootTupleH2 n S0 (3 * (q - p)) i) z2).card =
    2 * (3 * (q - p)) -
      (Finset.univ.filter (fun t : Fin (3 * (q - p)) =>
        z1 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩) =
        z2 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩))).card := by
  have hz1W : ∀ j, z1 j ∈ poolW n S0 a := (Finset.mem_filter.mp hz1).2.2
  have hz2W : ∀ j, z2 j ∈ poolW n S0 a := (Finset.mem_filter.mp hz2).2.2
  set X := rootTupleH2 n S0 (3 * (q - p)) i
  have hinter : (rootEdgesFinsetH2 (q := q) hp X z1 ∩ rootEdgesFinsetH2 (q := q) hp X z2).card =
      (Finset.univ.filter (fun t : Fin (3 * (q - p)) =>
        z1 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩) =
        z2 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩))).card := by
    have heq_set : rootEdgesFinsetH2 (q := q) hp X z1 ∩ rootEdgesFinsetH2 (q := q) hp X z2 =
        (Finset.univ.filter (fun t : Fin (3 * (q - p)) =>
          z1 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩) =
          z2 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩))).image
          (fun t => s(X t, z1 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩))) := by
      ext e
      simp only [Finset.mem_inter, rootEdgesFinsetH2, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_filter]
      constructor
      · rintro ⟨⟨t1, rfl⟩, ⟨t2, ht2⟩⟩
        rw [Sym2.eq_iff] at ht2
        rcases ht2 with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have ht : t2 = t1 := rootTupleH2_inj n S0 (3 * (q - p)) i h1
          subst ht
          exact ⟨t2, h2.symm, rfl⟩
        · exact absurd h1.symm (rootTupleH2_ne_poolW i t2 a (hz1W _))
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, rfl⟩, ⟨t, by rw [ht]⟩⟩
    rw [heq_set, Finset.card_image_of_injective]
    intro t1 t2 heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact rootTupleH2_inj n S0 (3 * (q - p)) i h1
    · exact absurd h1.symm (rootTupleH2_ne_poolW i t1 a (hz1W _))
  have h1 := Finset.card_union_add_card_inter
    (rootEdgesFinsetH2 (q := q) hp X z1) (rootEdgesFinsetH2 (q := q) hp X z2)
  rw [card_rootEdgesFinsetH2_pool hp i a hz1, card_rootEdgesFinsetH2_pool hp i a hz2, hinter] at h1
  omega

/-- Single-pool, single-root hit probability via Paley–Zygmund when `cycInPool hp a T` is large
and `deltaProper hp pr a T` is small. -/
lemma prob_hit_pool_ge {p q n S0 : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (hS0 : 1 ≤ S0) (hn_big : 8 * S0 * (3 * p) ≤ n)
    (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-(p : ℝ) / (q : ℝ)))
    (i : Fin ((n - S0 * ((n / 2) / S0)) / (3 * (q - p)))) (a : Fin S0)
    (T : Finset (Sym2 (Fin n)))
    (hcard_ge : ((injPoolTuples p n S0 a).card : ℝ) * (pr : ℝ) ^ (3 * p) / 2 ≤
      ((cycInPool hp a T).card : ℝ))
    (hdelta_le : deltaProper (q := q) hp pr a T ≤ (1 / 2 : ℝ) * (1 / (8 * (S0 : ℝ))) ^ (3 * p)) :
    (1 / 2 : ℝ) * (1 / (8 * (S0 : ℝ))) ^ (3 * p) / ((Nat.factorial (3 * p) : ℝ) + 2) ≤
      (SimpleGraph.binomialRandom (Fin n) pr).real
        {G : SimpleGraph (Fin n) |
          ∃ z ∈ cycInPool hp a T,
            rootEdgesFinsetH2 (q := q) hp (rootTupleH2 n S0 (3 * (q - p)) i) z ⊆
              edgeFinset n G ∩ crossEdgesIA n S0 (3 * (q - p)) i a} := by
  have hn : 1 ≤ n := by
    have : 1 ≤ S0 * p := Nat.mul_pos hS0 (by omega)
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS0_pos : (0 : ℝ) < (S0 : ℝ) := by exact_mod_cast hS0
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hpr_nn : (0 : ℝ) ≤ (pr : ℝ) := unitInterval.nonneg pr
  have hpr_pos : (0 : ℝ) < (pr : ℝ) := by rw [hpr]; positivity
  set X := rootTupleH2 n S0 (3 * (q - p)) i
  set C := cycInPool hp a T
  set c_mu : ℝ := (1 / 2 : ℝ) * (1 / (8 * (S0 : ℝ))) ^ (3 * p)
  have hc_pos : 0 < c_mu := by positivity
  have hc_le_one : c_mu ≤ 1 := by
    have hS0_ge1 : (1 : ℝ) ≤ (S0 : ℝ) := by exact_mod_cast hS0
    have h1 : (1 : ℝ) / (8 * (S0 : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h2 : ((1 : ℝ) / (8 * (S0 : ℝ))) ^ (3 * p) ≤ 1 := pow_le_one₀ (by positivity) h1
    dsimp only [c_mu]; linarith
  -- Count `Z(G) = ∑ z ∈ C, 1_{rootEdges X z ⊆ edgeFinset n G}`
  let Z (G : SimpleGraph (Fin n)) : ℝ :=
    ∑ z ∈ C, if rootEdgesFinsetH2 (q := q) hp X z ⊆ edgeFinset n G then (1 : ℝ) else 0
  have hZ_nn : ∀ G, 0 ≤ Z G := fun G =>
    Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have hC_sub_I : C ⊆ injPoolTuples p n S0 a := Finset.filter_subset _ _
  -- Compute `E[Z] = C.card * pr^(3 * (q - p))`
  have hEZ : gExp n pr Z = (C.card : ℝ) * (pr : ℝ) ^ (3 * (q - p)) := by
    dsimp only [Z]
    rw [gExp_sum]
    have hterm : ∀ z ∈ C,
        gExp n pr (fun G => if rootEdgesFinsetH2 (q := q) hp X z ⊆ edgeFinset n G then (1 : ℝ) else 0) =
          (pr : ℝ) ^ (3 * (q - p)) := by
      intro z hz
      have hzI := hC_sub_I hz
      rw [gExp_indicator_pred,
        binomialRandom_real_all_edges n pr _
          ((rootEdgesFinsetH2_subset_crossEdgesIA hp i a hzI).trans (crossEdgesIA_subset n S0 _ i a)),
        card_rootEdgesFinsetH2_pool hp i a hzI]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  -- Lower bound `E[Z] ≥ c_mu`
  have hEZ_ge : c_mu ≤ gExp n pr Z := by
    rw [hEZ]
    set n1 := (n / 2) / S0
    have hn1_ge : 2 * (3 * p) ≤ n1 := by
      have h1 : 2 * (3 * p) * S0 ≤ n / 2 := by
        have hdiv := Nat.div_add_mod n 2
        have hmod := Nat.mod_lt n (by norm_num : 0 < 2)
        nlinarith
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    have hn1_ge_n4 : (n : ℝ) / (4 * (S0 : ℝ)) ≤ (n1 : ℝ) := by
      have h1 : n / 2 < (n1 + 1) * S0 := by
        have hdiv := Nat.lt_div_mul_add (a := n / 2) (b := S0) (by omega)
        rw [add_mul, one_mul]; exact hdiv
      have h2 : n ≤ 2 * (n / 2) + 1 := by omega
      have h3 : 4 * S0 * n1 ≥ n := by
        have hle : n1 + 1 ≤ 2 * n1 := by omega
        have hlt : n / 2 < 2 * n1 * S0 := by nlinarith
        nlinarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (S0 : ℝ))]
      have h3r : (n : ℝ) ≤ 4 * (S0 : ℝ) * (n1 : ℝ) := by exact_mod_cast h3
      linarith only [h3r]
    have hI_ge : ((n : ℝ) / (8 * (S0 : ℝ))) ^ (3 * p) ≤ ((injPoolTuples p n S0 a).card : ℝ) := by
      have h1 := card_injPoolTuples_ge p n S0 a hn1_ge
      refine (pow_le_pow_left₀ (by positivity) ?_ (3 * p)).trans h1
      have : (n : ℝ) / (8 * (S0 : ℝ)) = ((n : ℝ) / (4 * (S0 : ℝ))) / 2 := by ring
      rw [this]; exact div_le_div_of_nonneg_right hn1_ge_n4 (by norm_num)
    have hprQ : (pr : ℝ) ^ (3 * q) = ((n : ℝ) ^ (3 * p))⁻¹ := by
      rw [hpr, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (n : ℝ) (3 * p), ← Real.rpow_neg hn_pos.le]
      congr 1; push_cast; field_simp [hq_pos.ne']
    have hpow_split : (pr : ℝ) ^ (3 * p) * (pr : ℝ) ^ (3 * (q - p)) = (pr : ℝ) ^ (3 * q) := by
      rw [← pow_add]; congr 1; omega
    calc c_mu
      _ = (1 / 2 : ℝ) * (((n : ℝ) / (8 * (S0 : ℝ))) ^ (3 * p) * ((n : ℝ) ^ (3 * p))⁻¹) := by
          dsimp only [c_mu]
          rw [div_pow, div_pow, one_pow]
          have hnp : (n : ℝ) ^ (3 * p) ≠ 0 := by positivity
          have h8p : (8 * (S0 : ℝ)) ^ (3 * p) ≠ 0 := by positivity
          field_simp [hnp, h8p]
      _ = (((n : ℝ) / (8 * (S0 : ℝ))) ^ (3 * p) * (pr : ℝ) ^ (3 * p) / 2) * (pr : ℝ) ^ (3 * (q - p)) := by
          rw [← hprQ, ← hpow_split]; ring
      _ ≤ (((injPoolTuples p n S0 a).card : ℝ) * (pr : ℝ) ^ (3 * p) / 2) * (pr : ℝ) ^ (3 * (q - p)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hI_ge (by positivity)
      _ ≤ (C.card : ℝ) * (pr : ℝ) ^ (3 * (q - p)) :=
          mul_le_mul_of_nonneg_right hcard_ge (by positivity)
  have hEZ_pos : 0 < gExp n pr Z := lt_of_lt_of_le hc_pos hEZ_ge
  -- Upper bound `E[Z^2] ≤ E[Z]^2 + (P! + 1) * E[Z]`
  have hEZ2_le : gExp n pr (fun G => (Z G) ^ 2) ≤
      (gExp n pr Z) ^ 2 + ((Nat.factorial (3 * p) : ℝ) + 1) * gExp n pr Z := by
    have hsq : ∀ G, (Z G) ^ 2 =
        ∑ z1 ∈ C, ∑ z2 ∈ C,
          if (rootEdgesFinsetH2 (q := q) hp X z1 ∪ rootEdgesFinsetH2 (q := q) hp X z2) ⊆ edgeFinset n G
          then (1 : ℝ) else 0 := by
      intro G
      dsimp only [Z]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun z1 _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z2 _ => ?_)
      simp only [Finset.union_subset_iff]
      split_ifs <;> simp_all
    have hfg : gExp n pr (fun G => (Z G) ^ 2) =
        gExp n pr (fun G => ∑ z1 ∈ C, ∑ z2 ∈ C,
          if (rootEdgesFinsetH2 (q := q) hp X z1 ∪ rootEdgesFinsetH2 (q := q) hp X z2) ⊆ edgeFinset n G
          then (1 : ℝ) else 0) := by
      dsimp only [gExp]
      exact Finset.sum_congr rfl (fun G _ => by rw [hsq G])
    rw [hfg, gExp_sum]
    have hinner : ∀ z1 ∈ C,
        gExp n pr (fun G => ∑ z2 ∈ C,
          if (rootEdgesFinsetH2 (q := q) hp X z1 ∪ rootEdgesFinsetH2 (q := q) hp X z2) ⊆ edgeFinset n G
          then (1 : ℝ) else 0) =
        ∑ z2 ∈ C, (pr : ℝ) ^ (rootEdgesFinsetH2 (q := q) hp X z1 ∪ rootEdgesFinsetH2 (q := q) hp X z2).card := by
      intro z1 hz1
      rw [gExp_sum]
      refine Finset.sum_congr rfl (fun z2 hz2 => ?_)
      rw [gExp_indicator_pred,
        binomialRandom_real_all_edges n pr _ (Finset.union_subset
          ((rootEdgesFinsetH2_subset_crossEdgesIA hp i a (hC_sub_I hz1)).trans (crossEdgesIA_subset n S0 _ i a))
          ((rootEdgesFinsetH2_subset_crossEdgesIA hp i a (hC_sub_I hz2)).trans (crossEdgesIA_subset n S0 _ i a)))]
    rw [Finset.sum_congr rfl hinner]
    -- Split inner sum for each `z1 ∈ C` into Disj, Same, PropOv
    have hz1_split : ∀ z1 ∈ C,
        ∑ z2 ∈ C, (pr : ℝ) ^ (rootEdgesFinsetH2 (q := q) hp X z1 ∪ rootEdgesFinsetH2 (q := q) hp X z2).card ≤
        (C.card : ℝ) * (pr : ℝ) ^ (2 * (3 * (q - p))) +
        (Nat.factorial (3 * p) : ℝ) * (pr : ℝ) ^ (3 * (q - p)) +
        ∑ z2 ∈ C.filter (fun z2 =>
            (∃ j : Fin (3 * p), z2 j ∈ Finset.univ.image z1) ∧
            (∃ j : Fin (3 * p), z2 j ∉ Finset.univ.image z1)),
          (pr : ℝ) ^ (2 * (3 * (q - p)) -
            (Finset.univ.filter (fun t : Fin (3 * (q - p)) =>
              z1 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩) =
              z2 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩))).card) := by
      intro z1 hz1
      have hz1I := hC_sub_I hz1
      let Disj := C.filter (fun z2 => ∀ j : Fin (3 * p), z2 j ∉ Finset.univ.image z1)
      let Same := C.filter (fun z2 => ∀ j : Fin (3 * p), z2 j ∈ Finset.univ.image z1)
      let PropOv := C.filter (fun z2 =>
        (∃ j : Fin (3 * p), z2 j ∈ Finset.univ.image z1) ∧
        (∃ j : Fin (3 * p), z2 j ∉ Finset.univ.image z1))
      have hcover : C = Disj ∪ (Same ∪ PropOv) := by
        ext z2; simp only [Disj, Same, PropOv, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hz2
          by_cases h1 : ∀ j, z2 j ∉ Finset.univ.image z1
          · exact Or.inl ⟨hz2, h1⟩
          · push Not at h1
            by_cases h2 : ∀ j, z2 j ∈ Finset.univ.image z1
            · exact Or.inr (Or.inl ⟨hz2, h2⟩)
            · push Not at h2
              exact Or.inr (Or.inr ⟨hz2, h1, h2⟩)
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj1 : Disjoint Disj (Same ∪ PropOv) := by
        rw [Finset.disjoint_left]
        intro z2 h1 h2
        have hno := (Finset.mem_filter.mp h1).2
        rw [Finset.mem_union] at h2
        rcases h2 with hs | hp'
        · exact hno ⟨0, by omega⟩ ((Finset.mem_filter.mp hs).2 ⟨0, by omega⟩)
        · rcases (Finset.mem_filter.mp hp').2.1 with ⟨j, hj⟩
          exact hno j hj
      have hdisj2 : Disjoint Same PropOv := by
        rw [Finset.disjoint_left]
        intro z2 h1 h2
        rcases (Finset.mem_filter.mp h2).2.2 with ⟨j, hj⟩
        exact hj ((Finset.mem_filter.mp h1).2 j)
      have hsum_eq : ∑ z2 ∈ C, (pr : ℝ) ^ (rootEdgesFinsetH2 (q := q) hp X z1 ∪ rootEdgesFinsetH2 (q := q) hp X z2).card =
          (∑ z2 ∈ Disj, (pr : ℝ) ^ (rootEdgesFinsetH2 (q := q) hp X z1 ∪ rootEdgesFinsetH2 (q := q) hp X z2).card) +
          (∑ z2 ∈ Same, (pr : ℝ) ^ (rootEdgesFinsetH2 (q := q) hp X z1 ∪ rootEdgesFinsetH2 (q := q) hp X z2).card) +
          (∑ z2 ∈ PropOv, (pr : ℝ) ^ (rootEdgesFinsetH2 (q := q) hp X z1 ∪ rootEdgesFinsetH2 (q := q) hp X z2).card) := by
        conv_lhs => rw [hcover]
        rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, add_assoc]
      rw [hsum_eq]
      -- Bound Disj
      have hDisj : ∑ z2 ∈ Disj, (pr : ℝ) ^ (rootEdgesFinsetH2 (q := q) hp X z1 ∪ rootEdgesFinsetH2 (q := q) hp X z2).card ≤
          (C.card : ℝ) * (pr : ℝ) ^ (2 * (3 * (q - p))) := by
        have hterm : ∀ z2 ∈ Disj,
            (pr : ℝ) ^ (rootEdgesFinsetH2 (q := q) hp X z1 ∪ rootEdgesFinsetH2 (q := q) hp X z2).card =
              (pr : ℝ) ^ (2 * (3 * (q - p))) := by
          intro z2 hz2
          have hz2I := hC_sub_I (Finset.mem_filter.mp hz2).1
          rw [card_rootEdgesFinsetH2_union hp i a hz1I hz2I]
          have h0 : (Finset.univ.filter (fun t : Fin (3 * (q - p)) =>
              z1 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩) =
              z2 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩))).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro t _ heq
            exact (Finset.mem_filter.mp hz2).2 _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, heq⟩)
          rw [h0, Nat.sub_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
      -- Bound Same
      have hSame : ∑ z2 ∈ Same, (pr : ℝ) ^ (rootEdgesFinsetH2 (q := q) hp X z1 ∪ rootEdgesFinsetH2 (q := q) hp X z2).card ≤
          (Nat.factorial (3 * p) : ℝ) * (pr : ℝ) ^ (3 * (q - p)) := by
        have hterm : ∀ z2 ∈ Same,
            (pr : ℝ) ^ (rootEdgesFinsetH2 (q := q) hp X z1 ∪ rootEdgesFinsetH2 (q := q) hp X z2).card ≤
              (pr : ℝ) ^ (3 * (q - p)) := by
          intro z2 _
          apply pow_le_pow_of_le_one hpr_nn (unitInterval.le_one pr)
          rw [← card_rootEdgesFinsetH2_pool hp i a hz1I]
          exact Finset.card_le_card Finset.subset_union_left
        have hcard : Same.card ≤ Nat.factorial (3 * p) :=
          card_same_range_le z1 Same (fun z2 hz2 =>
            ⟨(Finset.mem_filter.mp (hC_sub_I (Finset.mem_filter.mp hz2).1)).2.1,
             (Finset.mem_filter.mp hz2).2⟩)
        calc ∑ z2 ∈ Same, (pr : ℝ) ^ (rootEdgesFinsetH2 (q := q) hp X z1 ∪ rootEdgesFinsetH2 (q := q) hp X z2).card
          _ ≤ ∑ _z2 ∈ Same, (pr : ℝ) ^ (3 * (q - p)) := Finset.sum_le_sum hterm
          _ = (Same.card : ℝ) * (pr : ℝ) ^ (3 * (q - p)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Nat.factorial (3 * p) : ℝ) * (pr : ℝ) ^ (3 * (q - p)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      -- Rewrite PropOv
      have hProp : ∑ z2 ∈ PropOv, (pr : ℝ) ^ (rootEdgesFinsetH2 (q := q) hp X z1 ∪ rootEdgesFinsetH2 (q := q) hp X z2).card =
          ∑ z2 ∈ PropOv, (pr : ℝ) ^ (2 * (3 * (q - p)) -
            (Finset.univ.filter (fun t : Fin (3 * (q - p)) =>
              z1 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩) =
              z2 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩))).card) :=
        Finset.sum_congr rfl (fun z2 hz2 => by
          rw [card_rootEdgesFinsetH2_union hp i a hz1I (hC_sub_I (Finset.mem_filter.mp hz2).1)])
      linarith only [hDisj, hSame, hProp]
    calc ∑ z1 ∈ C, ∑ z2 ∈ C, (pr : ℝ) ^ (rootEdgesFinsetH2 (q := q) hp X z1 ∪ rootEdgesFinsetH2 (q := q) hp X z2).card
      _ ≤ ∑ z1 ∈ C, ((C.card : ℝ) * (pr : ℝ) ^ (2 * (3 * (q - p))) +
            (Nat.factorial (3 * p) : ℝ) * (pr : ℝ) ^ (3 * (q - p)) +
            ∑ z2 ∈ C.filter (fun z2 =>
                (∃ j : Fin (3 * p), z2 j ∈ Finset.univ.image z1) ∧
                (∃ j : Fin (3 * p), z2 j ∉ Finset.univ.image z1)),
              (pr : ℝ) ^ (2 * (3 * (q - p)) -
                (Finset.univ.filter (fun t : Fin (3 * (q - p)) =>
                  z1 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩) =
                  z2 (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩))).card)) :=
          Finset.sum_le_sum hz1_split
      _ = (C.card : ℝ) * ((C.card : ℝ) * (pr : ℝ) ^ (2 * (3 * (q - p)))) +
          (C.card : ℝ) * ((Nat.factorial (3 * p) : ℝ) * (pr : ℝ) ^ (3 * (q - p))) +
          deltaProper (q := q) hp pr a T := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, deltaProper, C]
      _ = (gExp n pr Z) ^ 2 + (Nat.factorial (3 * p) : ℝ) * gExp n pr Z + deltaProper (q := q) hp pr a T := by
          rw [hEZ, mul_pow, ← pow_mul, mul_comm (3 * (q - p)) 2]; ring
      _ ≤ (gExp n pr Z) ^ 2 + ((Nat.factorial (3 * p) : ℝ) + 1) * gExp n pr Z := by
          have hdl : deltaProper (q := q) hp pr a T ≤ gExp n pr Z := hdelta_le.trans hEZ_ge
          linarith only [hdl]
  -- Apply Paley–Zygmund!
  have hpz := gExp_paley_zygmund n pr Z hZ_nn
  have hsub_ev : {G : SimpleGraph (Fin n) | 0 < Z G} ⊆
      {G : SimpleGraph (Fin n) |
        ∃ z ∈ C, rootEdgesFinsetH2 (q := q) hp X z ⊆
          edgeFinset n G ∩ crossEdgesIA n S0 (3 * (q - p)) i a} := by
    intro G hpos
    change 0 < Z G at hpos
    change ∃ z ∈ C, _
    by_contra hno
    push Not at hno
    have hzero : Z G = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have hnsub : ¬ (rootEdgesFinsetH2 (q := q) hp X z ⊆ edgeFinset n G) := by
        intro hsub
        exact hno z hz (Finset.subset_inter hsub (rootEdgesFinsetH2_subset_crossEdgesIA hp i a (hC_sub_I hz)))
      simp [hnsub]
    linarith
  have hP_ge_pos : (SimpleGraph.binomialRandom (Fin n) pr).real {G | 0 < Z G} ≤
      (SimpleGraph.binomialRandom (Fin n) pr).real
        {G | ∃ z ∈ C, rootEdgesFinsetH2 (q := q) hp X z ⊆
          edgeFinset n G ∩ crossEdgesIA n S0 (3 * (q - p)) i a} :=
    measureReal_mono hsub_ev (measure_ne_top _ _)
  have hEZ2_pos : 0 < gExp n pr (fun G => (Z G) ^ 2) := by
    by_contra hle
    push Not at hle
    have h0 : gExp n pr (fun G => (Z G) ^ 2) ≤ 0 := hle
    have h1 : (gExp n pr Z) ^ 2 ≤ 0 :=
      hpz.trans (mul_nonpos_of_nonneg_of_nonpos MeasureTheory.measureReal_nonneg h0)
    nlinarith only [h1, hEZ_pos]
  have hden_pos : 0 < gExp n pr Z + ((Nat.factorial (3 * p) : ℝ) + 1) := by positivity
  have hden2_pos : 0 < (Nat.factorial (3 * p) : ℝ) + 2 := by positivity
  have hstep1 : gExp n pr Z / (gExp n pr Z + ((Nat.factorial (3 * p) : ℝ) + 1)) ≤
      (SimpleGraph.binomialRandom (Fin n) pr).real {G | 0 < Z G} := by
    rw [div_le_iff₀ hden_pos]
    have h1 : (gExp n pr Z) ^ 2 ≤
        (SimpleGraph.binomialRandom (Fin n) pr).real {G | 0 < Z G} *
          (gExp n pr Z * (gExp n pr Z + ((Nat.factorial (3 * p) : ℝ) + 1))) := by
      have : (gExp n pr Z) ^ 2 + ((Nat.factorial (3 * p) : ℝ) + 1) * gExp n pr Z =
          gExp n pr Z * (gExp n pr Z + ((Nat.factorial (3 * p) : ℝ) + 1)) := by ring
      rw [← this]
      exact hpz.trans (mul_le_mul_of_nonneg_left hEZ2_le MeasureTheory.measureReal_nonneg)
    have h2 : gExp n pr Z * gExp n pr Z ≤
        gExp n pr Z * ((SimpleGraph.binomialRandom (Fin n) pr).real {G | 0 < Z G} *
          (gExp n pr Z + ((Nat.factorial (3 * p) : ℝ) + 1))) := by
      linarith only [h1, sq (gExp n pr Z)]
    exact le_of_mul_le_mul_left h2 hEZ_pos
  have hstep2 : c_mu / ((Nat.factorial (3 * p) : ℝ) + 2) ≤
      gExp n pr Z / (gExp n pr Z + ((Nat.factorial (3 * p) : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hden2_pos hden_pos]
    have hF_nn : (0 : ℝ) ≤ (Nat.factorial (3 * p) : ℝ) := by positivity
    nlinarith only [hEZ_ge, hEZ_pos, hc_le_one, hF_nn]
  exact hstep2.trans (hstep1.trans hP_ge_pos)

/-- Main lower-tail size probability bound for `H2`:
`P[¬ ∃ X, S0 ≤ |nbhdSetH2 hp G X|]` is bounded by the pool Chebyshev + Markov error
plus `exp (-m * p_hit ^ S0)`. -/
theorem prob_size_fail_h2_le {p q n S0 : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (hS0 : 1 ≤ S0) (hn_big : 8 * S0 * (3 * p) ≤ n)
    (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-(p : ℝ) / (q : ℝ))) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) | ¬ ∃ X : Fin (3 * (q - p)) → Fin n,
        S0 ≤ (nbhdSetH2 (q := q) hp G X).card} ≤
    (S0 : ℝ) * (4 * ((Nat.factorial (3 * p) : ℝ) + (2 * (3 * p) : ℝ) ^ (3 * p)) *
      (8 * (S0 : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) +
    (S0 : ℝ) * (2 * (16 * (3 * p : ℝ) * (S0 : ℝ)) ^ (3 * p) *
      (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) +
    Real.exp (-(((n - S0 * ((n / 2) / S0)) / (3 * (q - p)) : ℕ) : ℝ) *
      ((1 / 2 : ℝ) * (1 / (8 * (S0 : ℝ))) ^ (3 * p) / ((Nat.factorial (3 * p) : ℝ) + 2)) ^ S0) := by
  have hn : 1 ≤ n := by
    have : 1 ≤ S0 * p := Nat.mul_pos hS0 (by omega)
    nlinarith
  have hS0_pos : (0 : ℝ) < (S0 : ℝ) := by exact_mod_cast hS0
  set kn := 3 * (q - p)
  set m := (n - S0 * ((n / 2) / S0)) / kn
  set U := allPoolIntEdges n S0
  set V := allCrossEdges n S0 kn
  set c_mu : ℝ := (1 / 2 : ℝ) * (1 / (8 * (S0 : ℝ))) ^ (3 * p)
  set p_hit : ℝ := c_mu / ((Nat.factorial (3 * p) : ℝ) + 2)
  have hc_pos : 0 < c_mu := by positivity
  have hp_hit_nn : 0 ≤ p_hit := by positivity
  let Good (T : Finset (Sym2 (Fin n))) : Prop :=
    ∀ a : Fin S0,
      ((injPoolTuples p n S0 a).card : ℝ) * (pr : ℝ) ^ (3 * p) / 2 ≤ ((cycInPool hp a T).card : ℝ) ∧
      deltaProper (q := q) hp pr a T ≤ c_mu
  let Bad (T C : Finset (Sym2 (Fin n))) : Prop :=
    ∀ i : Fin m, ¬ ∀ a : Fin S0,
      ∃ z ∈ cycInPool hp a T,
        rootEdgesFinsetH2 (q := q) hp (rootTupleH2 n S0 kn i) z ⊆ C ∩ crossEdgesIA n S0 kn i a
  -- Step 1: Deterministic inclusion `FailSize ⊆ {¬ Good} ∪ {Good ∧ Bad}`
  have hdet : {G : SimpleGraph (Fin n) | ¬ ∃ X : Fin kn → Fin n, S0 ≤ (nbhdSetH2 (q := q) hp G X).card} ⊆
      {G | ¬ Good (edgeFinset n G ∩ U)} ∪ {G | Good (edgeFinset n G ∩ U) ∧ Bad (edgeFinset n G ∩ U) (edgeFinset n G ∩ V)} := by
    intro G hfail
    by_cases hG : Good (edgeFinset n G ∩ U)
    · right
      refine ⟨hG, ?_⟩
      intro i hall
      apply hfail
      refine ⟨rootTupleH2 n S0 kn i, ?_⟩
      -- For each `a : Fin S0`, pick `z_a ∈ cycInPool hp a (edgeFinset n G ∩ U)` hitting `X_i`
      choose zf hzf_mem hzf_sub using hall
      have hmem_nbhd : ∀ a : Fin S0, zf a ⟨0, by omega⟩ ∈ nbhdSetH2 (q := q) hp G (rootTupleH2 n S0 kn i) := by
        intro a
        rw [nbhdSetH2, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [evalNbhd_nbhdPredH2 hp G (rootTupleH2 n S0 kn i) (zf a ⟨0, by omega⟩)]
        have hzI := (Finset.mem_filter.mp (hzf_mem a)).1
        have hzcyc := (Finset.mem_filter.mp (hzf_mem a)).2
        have hzinj := (Finset.mem_filter.mp hzI).2.1
        have hzW := (Finset.mem_filter.mp hzI).2.2
        refine ⟨rootTupleH2_inj n S0 kn i, zf a, rfl, hzinj,
          fun j t => rootTupleH2_ne_poolW i t a (hzW j), ?_, ?_⟩
        · intro j
          have he : s(zf a j, zf a (cycNext (by omega : 0 < 3 * p) j)) ∈ edgeFinset n G :=
            (Finset.mem_inter.mp (hzcyc (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))).1
          exact (Finset.mem_filter.mp he).2
        · intro t
          have he : s(rootTupleH2 n S0 kn i t,
              zf a (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩)) ∈ edgeFinset n G :=
            (Finset.mem_inter.mp (Finset.mem_inter.mp (hzf_sub a (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))).1).1
          exact (Finset.mem_filter.mp he).2
      have hinj_a : Function.Injective (fun a : Fin S0 => zf a ⟨0, by omega⟩) := by
        intro a1 a2 heq
        by_contra hne
        have h1 : zf a1 ⟨0, by omega⟩ ∈ poolW n S0 a1 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (hzf_mem a1)).1).2.2 ⟨0, by omega⟩
        have h2 : zf a2 ⟨0, by omega⟩ ∈ poolW n S0 a2 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (hzf_mem a2)).1).2.2 ⟨0, by omega⟩
        have heq' : zf a1 ⟨0, by omega⟩ = zf a2 ⟨0, by omega⟩ := heq
        rw [heq'] at h1
        exact Finset.disjoint_left.mp (disjoint_poolW hne) h1 h2
      have hcard_img : (Finset.univ.image (fun a : Fin S0 => zf a ⟨0, by omega⟩)).card = S0 := by
        rw [Finset.card_image_of_injective _ hinj_a, Finset.card_fin]
      calc S0 = (Finset.univ.image (fun a : Fin S0 => zf a ⟨0, by omega⟩)).card := hcard_img.symm
        _ ≤ (nbhdSetH2 (q := q) hp G (rootTupleH2 n S0 kn i)).card :=
            Finset.card_le_card (fun v hv => by
              rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
              exact hmem_nbhd a)
    · exact Or.inl hG
  -- Step 2: Bound `P[¬ Good]` via union bound + `prob_cycInPool_small_le` + Markov on `gExp_deltaProper_le`
  have hnotGood : (SimpleGraph.binomialRandom (Fin n) pr).real {G | ¬ Good (edgeFinset n G ∩ U)} ≤
      (S0 : ℝ) * (4 * ((Nat.factorial (3 * p) : ℝ) + (2 * (3 * p) : ℝ) ^ (3 * p)) *
        (8 * (S0 : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) +
      (S0 : ℝ) * (2 * (16 * (3 * p : ℝ) * (S0 : ℝ)) ^ (3 * p) *
        (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) := by
    have hsub_u : {G : SimpleGraph (Fin n) | ¬ Good (edgeFinset n G ∩ U)} ⊆
        ⋃ a ∈ (Finset.univ : Finset (Fin S0)),
          ({G | ((cycInPool hp a (edgeFinset n G ∩ U)).card : ℝ) <
            ((injPoolTuples p n S0 a).card : ℝ) * (pr : ℝ) ^ (3 * p) / 2} ∪
           {G | c_mu ≤ deltaProper (q := q) hp pr a (edgeFinset n G ∩ U)}) := by
      intro G hng
      change ¬ Good (edgeFinset n G ∩ U) at hng
      simp only [Good, not_forall, not_and_or, not_le] at hng
      rcases hng with ⟨a, h1 | h2⟩
      · exact Set.mem_biUnion (Finset.mem_univ a) (Or.inl h1)
      · exact Set.mem_biUnion (Finset.mem_univ a) (Or.inr h2.le)
    have hsum := binomialRandom_real_mono_biUnion pr Finset.univ _ _ hsub_u
    have hterm : ∀ a : Fin S0,
        (SimpleGraph.binomialRandom (Fin n) pr).real
          ({G | ((cycInPool hp a (edgeFinset n G ∩ U)).card : ℝ) <
            ((injPoolTuples p n S0 a).card : ℝ) * (pr : ℝ) ^ (3 * p) / 2} ∪
           {G | c_mu ≤ deltaProper (q := q) hp pr a (edgeFinset n G ∩ U)}) ≤
        4 * ((Nat.factorial (3 * p) : ℝ) + (2 * (3 * p) : ℝ) ^ (3 * p)) *
          (8 * (S0 : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) +
        2 * (16 * (3 * p : ℝ) * (S0 : ℝ)) ^ (3 * p) *
          (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by
      intro a
      have hu := MeasureTheory.measureReal_union_le
        (μ := SimpleGraph.binomialRandom (Fin n) pr)
        {G | ((cycInPool hp a (edgeFinset n G ∩ U)).card : ℝ) <
          ((injPoolTuples p n S0 a).card : ℝ) * (pr : ℝ) ^ (3 * p) / 2}
        {G | c_mu ≤ deltaProper (q := q) hp pr a (edgeFinset n G ∩ U)}
      have hcheb := prob_cycInPool_small_le (q := q) hp hpq hS0 hn_big pr hpr a
      have hmark : (SimpleGraph.binomialRandom (Fin n) pr).real
          {G | c_mu ≤ deltaProper (q := q) hp pr a (edgeFinset n G ∩ U)} ≤
          2 * (16 * (3 * p : ℝ) * (S0 : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) := by
        have hnn : ∀ G, 0 ≤ deltaProper (q := q) hp pr a (edgeFinset n G ∩ U) := by
          intro G; dsimp only [deltaProper]
          exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            pow_nonneg (unitInterval.nonneg pr) _))
        have hm := (gExp_markov n pr _ hnn hc_pos).trans
          (div_le_div_of_nonneg_right (gExp_deltaProper_le hp hpq hn pr hpr a) hc_pos.le)
        refine hm.trans_eq ?_
        dsimp only [c_mu]
        rw [div_pow, one_pow]
        have h16 : (16 * (3 * p : ℝ) * (S0 : ℝ)) ^ (3 * p) =
            (2 * (3 * p) : ℝ) ^ (3 * p) * (8 * (S0 : ℝ)) ^ (3 * p) := by
          rw [← mul_pow]; congr 1; ring
        rw [h16]
        have h8p : (8 * (S0 : ℝ)) ^ (3 * p) ≠ 0 := by positivity
        field_simp [h8p]
      exact hu.trans (add_le_add hcheb hmark)
    calc (SimpleGraph.binomialRandom (Fin n) pr).real {G | ¬ Good (edgeFinset n G ∩ U)}
      _ ≤ ∑ a ∈ (Finset.univ : Finset (Fin S0)), _ := hsum
      _ ≤ ∑ _a ∈ (Finset.univ : Finset (Fin S0)),
            (4 * ((Nat.factorial (3 * p) : ℝ) + (2 * (3 * p) : ℝ) ^ (3 * p)) *
              (8 * (S0 : ℝ)) ^ (3 * p) * (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ)) +
            2 * (16 * (3 * p : ℝ) * (S0 : ℝ)) ^ (3 * p) *
              (n : ℝ) ^ (-(1 : ℝ) / (3 * q : ℝ))) :=
          Finset.sum_le_sum (fun a _ => hterm a)
      _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  -- Step 3: Bound `P[Good ∧ Bad]` via `binomialRandom_real_cond_le` + independence across `i` and `a`
  have hGoodBad : (SimpleGraph.binomialRandom (Fin n) pr).real
      {G | Good (edgeFinset n G ∩ U) ∧ Bad (edgeFinset n G ∩ U) (edgeFinset n G ∩ V)} ≤
      Real.exp (-(m : ℝ) * p_hit ^ S0) := by
    apply binomialRandom_real_cond_le n pr U V (allPoolIntEdges_subset n S0) (allCrossEdges_subset n S0 kn)
      (disjoint_allPoolIntEdges_allCrossEdges n S0 kn) Good Bad (Real.exp (-(m : ℝ) * p_hit ^ S0))
      (Real.exp_pos _).le
    intro T _ hGT
    -- Rewrite `Bad T (edgeFinset n G ∩ V)` as `∀ i : Fin m, P_i (edgeFinset n G ∩ crossEdgesI i)`
    let Pi (i : Fin m) (E : Finset (Sym2 (Fin n))) : Prop :=
      ¬ ∀ a : Fin S0,
        ∃ z ∈ cycInPool hp a T,
          rootEdgesFinsetH2 (q := q) hp (rootTupleH2 n S0 kn i) z ⊆ E ∩ crossEdgesIA n S0 kn i a
    have hset_i : {G : SimpleGraph (Fin n) | Bad T (edgeFinset n G ∩ V)} =
        {G : SimpleGraph (Fin n) | ∀ i ∈ (Finset.univ : Finset (Fin m)),
          Pi i (edgeFinset n G ∩ crossEdgesI n S0 kn i)} := by
      ext G; simp only [Set.mem_ofPred_eq, Bad, Pi, Finset.mem_univ, true_implies]
      refine forall_congr' (fun i => not_congr (forall_congr' (fun a => exists_congr (fun z => and_congr_right (fun _ => ?_)))))
      have hsub1 : crossEdgesIA n S0 kn i a ⊆ V :=
        (Finset.subset_biUnion_of_mem (u := crossEdgesIA n S0 kn i) (Finset.mem_univ a)).trans
          (Finset.subset_biUnion_of_mem (u := crossEdgesI n S0 kn) (Finset.mem_univ i))
      have hsub2 : crossEdgesIA n S0 kn i a ⊆ crossEdgesI n S0 kn i :=
        Finset.subset_biUnion_of_mem (u := crossEdgesIA n S0 kn i) (Finset.mem_univ a)
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub1,
        Finset.inter_assoc, Finset.inter_eq_right.mpr hsub2]
    rw [hset_i, binomialRandom_real_indep_finset n pr Finset.univ (crossEdgesI n S0 kn)
      (fun i _ => crossEdgesI_subset n S0 kn i)
      (by simpa using pairwiseDisjoint_crossEdgesI n S0 kn) Pi]
    -- Bound each factor `P[Pi i] ≤ 1 - p_hit ^ S0`
    have hfactor : ∀ i : Fin m,
        (SimpleGraph.binomialRandom (Fin n) pr).real
          {G | Pi i (edgeFinset n G ∩ crossEdgesI n S0 kn i)} ≤ 1 - p_hit ^ S0 := by
      intro i
      let HitA (a : Fin S0) (E : Finset (Sym2 (Fin n))) : Prop :=
        ∃ z ∈ cycInPool hp a T,
          rootEdgesFinsetH2 (q := q) hp (rootTupleH2 n S0 kn i) z ⊆ E
      have hcomp : (SimpleGraph.binomialRandom (Fin n) pr).real
            {G | Pi i (edgeFinset n G ∩ crossEdgesI n S0 kn i)} =
          1 - (SimpleGraph.binomialRandom (Fin n) pr).real
            {G | ∀ a ∈ (Finset.univ : Finset (Fin S0)), HitA a (edgeFinset n G ∩ crossEdgesIA n S0 kn i a)} := by
        have hcompl_eq : {G : SimpleGraph (Fin n) | Pi i (edgeFinset n G ∩ crossEdgesI n S0 kn i)} =
            ({G : SimpleGraph (Fin n) | ∀ a ∈ (Finset.univ : Finset (Fin S0)),
              HitA a (edgeFinset n G ∩ crossEdgesIA n S0 kn i a)})ᶜ := by
          ext G; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Pi, HitA, Finset.mem_univ, true_implies]
          refine not_congr (forall_congr' (fun a => exists_congr (fun z => and_congr_right (fun _ => ?_))))
          have hsub : crossEdgesIA n S0 kn i a ⊆ crossEdgesI n S0 kn i :=
            Finset.subset_biUnion_of_mem (u := crossEdgesIA n S0 kn i) (Finset.mem_univ a)
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
        rw [hcompl_eq, MeasureTheory.probReal_compl_eq_one_sub (Prob.measurableSet_of_fin n _)]
      rw [hcomp, binomialRandom_real_indep_finset n pr Finset.univ (crossEdgesIA n S0 kn i)
        (fun a _ => crossEdgesIA_subset n S0 kn i a)
        (by simpa using pairwiseDisjoint_crossEdgesIA n S0 kn i) HitA]
      have hprod_ge : p_hit ^ S0 ≤
          ∏ a ∈ (Finset.univ : Finset (Fin S0)),
            (SimpleGraph.binomialRandom (Fin n) pr).real
              {G | HitA a (edgeFinset n G ∩ crossEdgesIA n S0 kn i a)} := by
        have h1 : ∀ a ∈ (Finset.univ : Finset (Fin S0)),
            p_hit ≤ (SimpleGraph.binomialRandom (Fin n) pr).real
              {G | HitA a (edgeFinset n G ∩ crossEdgesIA n S0 kn i a)} := fun a _ =>
          prob_hit_pool_ge hp hpq hS0 hn_big pr hpr i a T (hGT a).1 (hGT a).2
        calc p_hit ^ S0
          _ = ∏ _a ∈ (Finset.univ : Finset (Fin S0)), p_hit := by rw [Finset.prod_const, Finset.card_fin]
          _ ≤ _ := by
              have hprod_mono : ∀ (B : Finset (Fin S0)),
                  ∏ _a ∈ B, p_hit ≤ ∏ a ∈ B, (SimpleGraph.binomialRandom (Fin n) pr).real
                    {G | HitA a (edgeFinset n G ∩ crossEdgesIA n S0 kn i a)} := by
                intro B
                induction B using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.prod_insert ha, Finset.prod_insert ha]
                  exact mul_le_mul (h1 a (Finset.mem_univ a)) ih
                    (Finset.prod_nonneg (fun _ _ => hp_hit_nn)) MeasureTheory.measureReal_nonneg
              exact hprod_mono Finset.univ
      linarith only [hprod_ge]
    -- Combine product of `m` factors `≤ (1 - p_hit^S0)^m ≤ exp(-m * p_hit^S0)`
    have h1sub_nn : 0 ≤ 1 - p_hit ^ S0 := by
      have hp_le1 : p_hit ≤ 1 := by
        dsimp only [p_hit, c_mu]
        have hS0_ge1 : (1 : ℝ) ≤ (S0 : ℝ) := by exact_mod_cast hS0
        have h1 : (1 : ℝ) / (8 * (S0 : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have h2 : ((1 : ℝ) / (8 * (S0 : ℝ))) ^ (3 * p) ≤ 1 := pow_le_one₀ (by positivity) h1
        rw [div_le_one (by positivity)]
        have hF_nn : (0 : ℝ) ≤ (Nat.factorial (3 * p) : ℝ) := by positivity
        linarith
      have : p_hit ^ S0 ≤ 1 := pow_le_one₀ hp_hit_nn hp_le1
      linarith
    have hprod_le : ∏ i ∈ (Finset.univ : Finset (Fin m)),
        (SimpleGraph.binomialRandom (Fin n) pr).real
          {G | Pi i (edgeFinset n G ∩ crossEdgesI n S0 kn i)} ≤ (1 - p_hit ^ S0) ^ m := by
      have hprod_mono : ∀ (B : Finset (Fin m)),
          ∏ i ∈ B, (SimpleGraph.binomialRandom (Fin n) pr).real
            {G | Pi i (edgeFinset n G ∩ crossEdgesI n S0 kn i)} ≤ ∏ _i ∈ B, (1 - p_hit ^ S0) := by
        intro B
        induction B using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi]
          exact mul_le_mul (hfactor i) ih
            (Finset.prod_nonneg (fun _ _ => MeasureTheory.measureReal_nonneg)) h1sub_nn
      calc ∏ i ∈ (Finset.univ : Finset (Fin m)),
            (SimpleGraph.binomialRandom (Fin n) pr).real
              {G | Pi i (edgeFinset n G ∩ crossEdgesI n S0 kn i)}
        _ ≤ ∏ _i ∈ (Finset.univ : Finset (Fin m)), (1 - p_hit ^ S0) := hprod_mono Finset.univ
        _ = (1 - p_hit ^ S0) ^ m := by rw [Finset.prod_const, Finset.card_fin]
    have hexp_step : (1 - p_hit ^ S0) ^ m ≤ Real.exp (-(m : ℝ) * p_hit ^ S0) := by
      have h1 : 1 - p_hit ^ S0 ≤ Real.exp (-(p_hit ^ S0)) := by
        have := Real.add_one_le_exp (-(p_hit ^ S0))
        linarith
      calc (1 - p_hit ^ S0) ^ m
        _ ≤ (Real.exp (-(p_hit ^ S0))) ^ m := pow_le_pow_left₀ h1sub_nn h1 m
        _ = Real.exp ((m : ℝ) * -(p_hit ^ S0)) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp (-(m : ℝ) * p_hit ^ S0) := by ring_nf
    exact hprod_le.trans hexp_step
  -- Combine Step 1, Step 2, Step 3
  have hu := (measureReal_mono (μ := SimpleGraph.binomialRandom (Fin n) pr) hdet (measure_ne_top _ _)).trans
    (MeasureTheory.measureReal_union_le
      {G | ¬ Good (edgeFinset n G ∩ U)}
      {G | Good (edgeFinset n G ∩ U) ∧ Bad (edgeFinset n G ∩ U) (edgeFinset n G ∩ V)})
  exact hu.trans (add_le_add hnotGood hGoodBad)

end ShelahSpencerZeroOneLaw.H2Size
