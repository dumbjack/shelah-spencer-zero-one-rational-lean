module

public import Mathlib
public import Solution.ProbBounds
public import Solution.LogicTower
public import Solution.H1

/-!
# Specification, Arithmetic, and Self-Consistent Cuts for `H2Univ` (`2 ≤ p < q`, `gcd(p, q) = 1`)

Defines:
1. `binomialRandom_real_selfConsistent_cut_le`: general conditioning lemma for self-consistent
   random cuts `Ucut : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n))`.
2. Exact modular arithmetic for the two-branch + join + trunk BFS gadget
   (`betaB`, `dB`, `tx`, `betaT`, `dT`, `st`, `krH2`, `slotB`, `slotT`).
3. First-order definable predicate `relPredH2 p q : DefPred (krH2 p q + 3)` and its
   Finset semantics `layerBSet` / `trunkSet`.
4. Self-consistency lemmas for the single-entity upper-bound cuts, family private-witness
   cuts, and the final `IsoV` cut.
5. Elementary real / Bernoulli / Chernoff specialization helpers.
-/

@[expose] public section

open FirstOrder Filter MeasureTheory Finset unitInterval
open scoped Classical

namespace ShelahSpencerZeroOneLaw.H2UnivSpec

open ShelahSpencerZeroOneLaw.H1
open ShelahSpencerZeroOneLaw.LogicTower

/-! ## Part 1: Self-Consistent Cut Conditioning Lemma -/

/-- Conditioning lemma for a self-consistent cut `Ucut : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n))`.
If `Ucut E ⊆ allEdges n` and `Ucut ((E \ Ucut E) ∪ E') = Ucut E` for all `E' ⊆ Ucut E`,
then `P[Good (E \ Ucut E) ∧ Bad (E \ Ucut E) (E ∩ Ucut E)] ≤ ε` whenever the conditional
probability on every admissible exterior `Hout` is at most `ε`. -/
lemma binomialRandom_real_selfConsistent_cut_le (n : ℕ) (pr : I)
    (Ucut : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)))
    (hUsub : ∀ E, Ucut E ⊆ allEdges n)
    (hUsc : ∀ E, ∀ E' ⊆ Ucut E, Ucut ((E \ Ucut E) ∪ E') = Ucut E)
    (Good : Finset (Sym2 (Fin n)) → Prop)
    (Bad : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hbound : ∀ Hout ⊆ allEdges n, Disjoint Hout (Ucut Hout) → Good Hout →
      (SimpleGraph.binomialRandom (Fin n) pr).real
        {G : SimpleGraph (Fin n) | Bad Hout (edgeFinset n G ∩ Ucut Hout)} ≤ ε) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) |
        Good (edgeFinset n G \ Ucut (edgeFinset n G)) ∧
        Bad (edgeFinset n G \ Ucut (edgeFinset n G)) (edgeFinset n G ∩ Ucut (edgeFinset n G))} ≤ ε := by
  classical
  have hUidem : ∀ E, Ucut (E \ Ucut E) = Ucut E := fun E => by
    have h := hUsc E ∅ (Finset.empty_subset _)
    simpa using h
  have hfiber_iff : ∀ Hout ⊆ allEdges n, Disjoint Hout (Ucut Hout) →
      ∀ G : SimpleGraph (Fin n),
        edgeFinset n G \ Ucut (edgeFinset n G) = Hout ↔
        edgeFinset n G ∩ (allEdges n \ Ucut Hout) = Hout := by
    intro Hout _ hHdisj G
    have hGsub : edgeFinset n G ⊆ allEdges n := edgeFinset_subset_allEdges n G
    have hsdiff_eq : edgeFinset n G ∩ (allEdges n \ Ucut Hout) = edgeFinset n G \ Ucut Hout := by
      ext e; simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hGsub h1, h2⟩⟩
    rw [hsdiff_eq]
    constructor
    · intro h
      have hUeq : Ucut Hout = Ucut (edgeFinset n G) := by
        rw [← h, hUidem]
      rw [hUeq, h]
    · intro h
      have hdecomp : edgeFinset n G = (Hout \ Ucut Hout) ∪ (edgeFinset n G ∩ Ucut Hout) := by
        rw [Finset.sdiff_eq_self_of_disjoint hHdisj]
        ext e
        simp only [Finset.mem_union, Finset.mem_inter]
        have he_iff : e ∈ Hout ↔ e ∈ edgeFinset n G ∧ e ∉ Ucut Hout := by
          conv_lhs => rw [← h]
          exact Finset.mem_sdiff
        rw [he_iff]
        tauto
      have hUeq : Ucut (edgeFinset n G) = Ucut Hout := by
        rw [hdecomp]
        exact hUsc Hout (edgeFinset n G ∩ Ucut Hout) Finset.inter_subset_right
      rw [hUeq, h]
  set S : Finset (Finset (Sym2 (Fin n))) :=
    (allEdges n).powerset.filter (fun Hout => Disjoint Hout (Ucut Hout) ∧ Good Hout)
  set Ev : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) |
      Good (edgeFinset n G \ Ucut (edgeFinset n G)) ∧
      Bad (edgeFinset n G \ Ucut (edgeFinset n G)) (edgeFinset n G ∩ Ucut (edgeFinset n G))}
  have hcover : Ev ⊆ ⋃ Hout ∈ S,
      {G : SimpleGraph (Fin n) |
        edgeFinset n G ∩ (allEdges n \ Ucut Hout) = Hout ∧
        Bad Hout (edgeFinset n G ∩ Ucut Hout)} := by
    intro G hG
    set Hout := edgeFinset n G \ Ucut (edgeFinset n G)
    have hHsub : Hout ⊆ allEdges n := Finset.sdiff_subset.trans (edgeFinset_subset_allEdges n G)
    have hUeq : Ucut Hout = Ucut (edgeFinset n G) := hUidem (edgeFinset n G)
    have hHdisj : Disjoint Hout (Ucut Hout) := by
      rw [hUeq]; exact Finset.sdiff_disjoint
    have hHmem : Hout ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hHsub, hHdisj, hG.1⟩
    refine Set.mem_biUnion hHmem ⟨(hfiber_iff Hout hHsub hHdisj G).mp rfl, ?_⟩
    rw [hUeq]
    exact hG.2
  have hmono : (SimpleGraph.binomialRandom (Fin n) pr).real Ev ≤
      ∑ Hout ∈ S, (SimpleGraph.binomialRandom (Fin n) pr).real
        {G : SimpleGraph (Fin n) |
          edgeFinset n G ∩ (allEdges n \ Ucut Hout) = Hout ∧
          Bad Hout (edgeFinset n G ∩ Ucut Hout)} := by
    calc (SimpleGraph.binomialRandom (Fin n) pr).real Ev
      _ ≤ (SimpleGraph.binomialRandom (Fin n) pr).real
            (⋃ Hout ∈ S, {G : SimpleGraph (Fin n) |
              edgeFinset n G ∩ (allEdges n \ Ucut Hout) = Hout ∧
              Bad Hout (edgeFinset n G ∩ Ucut Hout)}) :=
          measureReal_mono hcover (measure_ne_top _ _)
      _ ≤ _ := by
          rw [measureReal_def]
          have h1 := measure_biUnion_finset_le (μ := SimpleGraph.binomialRandom (Fin n) pr) S
            (fun Hout => {G : SimpleGraph (Fin n) |
              edgeFinset n G ∩ (allEdges n \ Ucut Hout) = Hout ∧
              Bad Hout (edgeFinset n G ∩ Ucut Hout)})
          have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) h1
          rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at h2
          exact h2
  have hterm : ∀ Hout ∈ S,
      (SimpleGraph.binomialRandom (Fin n) pr).real
        {G : SimpleGraph (Fin n) |
          edgeFinset n G ∩ (allEdges n \ Ucut Hout) = Hout ∧
          Bad Hout (edgeFinset n G ∩ Ucut Hout)} ≤
      (SimpleGraph.binomialRandom (Fin n) pr).real
        {G : SimpleGraph (Fin n) | edgeFinset n G \ Ucut (edgeFinset n G) = Hout} * ε := by
    intro Hout hHmem
    have hHfilt := Finset.mem_filter.mp hHmem
    have hHsub : Hout ⊆ allEdges n := Finset.mem_powerset.mp hHfilt.1
    have hHdisj : Disjoint Hout (Ucut Hout) := hHfilt.2.1
    have hHgood : Good Hout := hHfilt.2.2
    let U2 : Fin 2 → Finset (Sym2 (Fin n)) := ![allEdges n \ Ucut Hout, Ucut Hout]
    let P2 : Fin 2 → Finset (Sym2 (Fin n)) → Prop := ![fun T => T = Hout, fun T => Bad Hout T]
    have hU2sub : ∀ i ∈ (Finset.univ : Finset (Fin 2)), U2 i ⊆ allEdges n := by
      intro i _; fin_cases i
      · exact Finset.sdiff_subset
      · exact hUsub Hout
    have hU2disj : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint U2 := by
      intro i _ j _ hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact Finset.sdiff_disjoint
      · exact Finset.sdiff_disjoint.symm
      · exact absurd rfl hij
    have hind := binomialRandom_real_indep_finset n pr Finset.univ U2 hU2sub hU2disj P2
    have hset_eq : {G : SimpleGraph (Fin n) |
        edgeFinset n G ∩ (allEdges n \ Ucut Hout) = Hout ∧
        Bad Hout (edgeFinset n G ∩ Ucut Hout)} =
      {G : SimpleGraph (Fin n) | ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        P2 i (edgeFinset n G ∩ U2 i)} := by
      ext G; simp only [Set.mem_ofPred_eq, Finset.mem_univ, true_implies, Fin.forall_fin_two, U2, P2]
      rfl
    rw [hset_eq, hind, Fin.prod_univ_two]
    have hfib_eq : {G : SimpleGraph (Fin n) | P2 0 (edgeFinset n G ∩ U2 0)} =
        {G : SimpleGraph (Fin n) | edgeFinset n G \ Ucut (edgeFinset n G) = Hout} := by
      ext G; simp only [Set.mem_ofPred_eq, P2, U2, Matrix.cons_val_zero]
      exact (hfiber_iff Hout hHsub hHdisj G).symm
    rw [hfib_eq]
    exact mul_le_mul_of_nonneg_left (hbound Hout hHsub hHdisj hHgood) measureReal_nonneg
  have hsum_fib : ∑ Hout ∈ S,
      (SimpleGraph.binomialRandom (Fin n) pr).real
        {G : SimpleGraph (Fin n) | edgeFinset n G \ Ucut (edgeFinset n G) = Hout} ≤ 1 := by
    have hdisj : (S : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint
        (fun Hout => {G : SimpleGraph (Fin n) | edgeFinset n G \ Ucut (edgeFinset n G) = Hout}) := by
      intro H1 _ H2 _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro G h1 h2
      exact hne (h1.symm.trans h2)
    have heq : ∑ Hout ∈ S,
        (SimpleGraph.binomialRandom (Fin n) pr).real
          {G : SimpleGraph (Fin n) | edgeFinset n G \ Ucut (edgeFinset n G) = Hout} =
        (SimpleGraph.binomialRandom (Fin n) pr).real
          (⋃ Hout ∈ S, {G : SimpleGraph (Fin n) | edgeFinset n G \ Ucut (edgeFinset n G) = Hout}) := by
      rw [measureReal_def,
        measure_biUnion_finset hdisj (fun _ _ => Prob.measurableSet_of_fin n _),
        ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      rfl
    rw [heq]
    calc (SimpleGraph.binomialRandom (Fin n) pr).real _
      _ ≤ (SimpleGraph.binomialRandom (Fin n) pr).real Set.univ :=
          measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
      _ = 1 := by simp [measureReal_def]
  calc (SimpleGraph.binomialRandom (Fin n) pr).real Ev
    _ ≤ ∑ Hout ∈ S, (SimpleGraph.binomialRandom (Fin n) pr).real
          {G : SimpleGraph (Fin n) |
            edgeFinset n G ∩ (allEdges n \ Ucut Hout) = Hout ∧
            Bad Hout (edgeFinset n G ∩ Ucut Hout)} := hmono
    _ ≤ ∑ Hout ∈ S, (SimpleGraph.binomialRandom (Fin n) pr).real
          {G : SimpleGraph (Fin n) | edgeFinset n G \ Ucut (edgeFinset n G) = Hout} * ε :=
        Finset.sum_le_sum hterm
    _ = (∑ Hout ∈ S, (SimpleGraph.binomialRandom (Fin n) pr).real
          {G : SimpleGraph (Fin n) | edgeFinset n G \ Ucut (edgeFinset n G) = Hout}) * ε := by
        rw [Finset.sum_mul]
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hsum_fib hε
    _ = ε := one_mul ε

/-! ## Part 2: Exact Modular Arithmetic for the Two-Branch + Join + Trunk Gadget -/

/-- Branch layer exponent numerator `βB(j) = ((j + 1) * q) % p`. -/
def betaB (p q j : ℕ) : ℕ := ((j + 1) * q) % p

/-- Number of root edges to `r` at branch layer `j`. -/
def dB (p q : ℕ) : ℕ → ℕ
  | 0 => q / p - 1
  | j + 1 => (betaB p q j + q) / p - 1

lemma exists_tx {p q : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p q) :
    ∃ j < p - 1, betaB p q j = p - 1 := by
  have : NeZero p := ⟨by omega⟩
  have hu : IsUnit (q : ZMod p) := (ZMod.isUnit_iff_coprime q p).mpr hcop.symm
  let u := hu.unit
  let a : ZMod p := (-1 : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)
  have ha_mul : a * (q : ZMod p) = -1 := by
    change (-1 : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (u : ZMod p) = -1
    rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ha_mul
    have h1 : (1 : ZMod p) = 0 := by
      have := congrArg Neg.neg ha_mul
      simpa using this.symm
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hval
    omega
  have hval_pos : 0 < a.val := by
    by_contra h0
    have h0' : a.val = 0 := by omega
    apply ha_ne
    rw [← ZMod.natCast_zmod_val a, h0', Nat.cast_zero]
  have hval_lt : a.val < p := a.val_lt
  refine ⟨a.val - 1, by omega, ?_⟩
  dsimp only [betaB]
  have hadd : a.val - 1 + 1 = a.val := by omega
  rw [hadd]
  have hcast : ((a.val * q : ℕ) : ZMod p) = (-1 : ZMod p) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ha_mul]
  have hval_eq := congrArg ZMod.val hcast
  rw [ZMod.val_natCast] at hval_eq
  have hneg1 : (-1 : ZMod p).val = p - 1 := by
    have h1 : ((p - 1 : ℕ) : ZMod p) = (-1 : ZMod p) := by
      have hp1 : (p - 1 : ℕ) + 1 = p := by omega
      have : (((p - 1 : ℕ) + 1 : ℕ) : ZMod p) = 0 := by rw [hp1, ZMod.natCast_self]
      push_cast at this
      exact eq_neg_of_add_eq_zero_left this
    rw [← h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [hneg1] at hval_eq
  exact hval_eq

/-- Terminal branch index `tx < p - 1` with `betaB p q tx = p - 1`. -/
noncomputable def tx (p q : ℕ) : ℕ :=
  if h : ∃ j < p - 1, betaB p q j = p - 1 then Classical.choose h else 0

lemma tx_lt {p q : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p q) :
    tx p q < p - 1 := by
  simp only [tx, exists_tx hp hcop, ↓reduceDIte]
  exact (Classical.choose_spec (exists_tx hp hcop)).1

lemma betaB_tx {p q : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p q) :
    betaB p q (tx p q) = p - 1 := by
  simp only [tx, exists_tx hp hcop, ↓reduceDIte]
  exact (Classical.choose_spec (exists_tx hp hcop)).2

lemma betaB_bounds {p q j : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p q) (hj : j < p - 1) :
    1 ≤ betaB p q j ∧ betaB p q j ≤ p - 1 := by
  dsimp only [betaB]
  have hlt : ((j + 1) * q) % p < p := Nat.mod_lt _ (by omega)
  refine ⟨?_, by omega⟩
  by_contra h0
  have h0' : ((j + 1) * q) % p = 0 := by omega
  have hdvd : p ∣ (j + 1) * q := Nat.dvd_of_mod_eq_zero h0'
  have hdvd1 : p ∣ j + 1 := hcop.dvd_of_dvd_mul_right hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd1
  omega

lemma betaB_zero_eq {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    betaB p q 0 + (dB p q 0 + 1) * p = q := by
  dsimp only [betaB, dB]
  have hdiv : 1 ≤ q / p := Nat.div_pos (by omega) (by omega)
  have hadd : q / p - 1 + 1 = q / p := by omega
  rw [Nat.zero_add, one_mul, hadd]
  have h := Nat.div_add_mod q p
  linarith

lemma betaB_succ_eq {p q j : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    betaB p q (j + 1) + (dB p q (j + 1) + 1) * p = betaB p q j + q := by
  dsimp only [betaB, dB]
  have hdiv : 1 ≤ (((j + 1) * q) % p + q) / p := Nat.div_pos (by omega) (by omega)
  have hadd : (((j + 1) * q) % p + q) / p - 1 + 1 = (((j + 1) * q) % p + q) / p := by omega
  rw [hadd]
  have hmod : ((j + 1 + 1) * q) % p = (((j + 1) * q) % p + q) % p := by
    rw [show (j + 1 + 1) * q = (j + 1) * q + q by ring, Nat.add_mod]
    simp [Nat.add_mod]
  rw [hmod]
  have h := Nat.div_add_mod (((j + 1) * q) % p + q) p
  linarith

/-- Trunk layer exponent numerator `βT(k) ∈ {1, ..., p}`, with `βT(k) ≡ (k + 1) * q - 2 (mod p)`. -/
def betaT (p q k : ℕ) : ℕ := ((k + 1) * q - 3) % p + 1

/-- Number of root edges to `r` at trunk layer `k`. -/
def dT (p q : ℕ) : ℕ → ℕ
  | 0 => (q - 3) / p
  | k + 1 => (betaT p q k + q - p - 1) / p

lemma betaT_bounds {p q k : ℕ} (hp : 2 ≤ p) :
    1 ≤ betaT p q k ∧ betaT p q k ≤ p := by
  dsimp only [betaT]
  have hlt := Nat.mod_lt ((k + 1) * q - 3) (by omega : 0 < p)
  omega

lemma betaT_zero_eq {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    betaT p q 0 + dT p q 0 * p = q - 2 := by
  dsimp only [betaT, dT]
  rw [Nat.zero_add, one_mul]
  have h := Nat.div_add_mod (q - 3) p
  have hmul : (q - 3) / p * p = p * ((q - 3) / p) := mul_comm _ _
  omega

lemma betaT_succ_eq {p q k : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    betaT p q (k + 1) + (dT p q (k + 1) + 1) * p = betaT p q k + q := by
  dsimp only [betaT, dT]
  have hq3 : 3 ≤ q := by omega
  have hge1 : 3 ≤ (k + 1) * q := by nlinarith
  have hge2 : 3 ≤ (k + 1 + 1) * q := by nlinarith
  have hmod : ((k + 1 + 1) * q - 3) % p = ((((k + 1) * q - 3) % p + 1) + q - p - 1) % p := by
    have h1 : (((k + 1) * q - 3) % p + 1) + q - p - 1 = ((k + 1) * q - 3) % p + (q - p) := by omega
    rw [h1]
    have h2 : (k + 1 + 1) * q - 3 = ((k + 1) * q - 3) + (q - p) + p := by
      have : (k + 1 + 1) * q = (k + 1) * q + q := by ring
      omega
    rw [h2, Nat.add_mod_right, Nat.add_mod]
    simp [Nat.add_mod]
  rw [hmod]
  have h := Nat.div_add_mod ((((k + 1) * q - 3) % p + 1) + q - p - 1) p
  have hpos : p + 1 ≤ (((k + 1) * q - 3) % p + 1) + q := by omega
  have hmul : (((k + 1) * q - 3) % p + 1 + q - p - 1) / p * p =
      p * ((((k + 1) * q - 3) % p + 1 + q - p - 1) / p) := mul_comm _ _
  have hmul2 : ((((k + 1) * q - 3) % p + 1 + q - p - 1) / p + 1) * p =
      (((k + 1) * q - 3) % p + 1 + q - p - 1) / p * p + p := by ring
  omega

lemma betaT_eq_p_iff {p q k : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    betaT p q k = p ↔ p ∣ ((k + 1) * q - 2) := by
  dsimp only [betaT]
  have hge : 3 ≤ (k + 1) * q := by nlinarith
  constructor
  · intro h
    have hm : ((k + 1) * q - 3) % p = p - 1 := by omega
    have hdiv := Nat.div_add_mod ((k + 1) * q - 3) p
    refine ⟨((k + 1) * q - 3) / p + 1, ?_⟩
    rw [mul_add, mul_one]
    omega
  · rintro ⟨m, hm⟩
    have hm_pos : 1 ≤ m := by
      by_contra h0; push Not at h0
      have h0' : m = 0 := by omega
      rw [h0', mul_zero] at hm
      omega
    have heq : (k + 1) * q - 3 = (m - 1) * p + (p - 1) := by
      have : p * m = (m - 1) * p + p := by
        conv_lhs => rw [mul_comm, show m = (m - 1) + 1 by omega]
        ring
      omega
    rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega

lemma exists_st {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q) :
    ∃ k < p, betaT p q k = p := by
  have : NeZero p := ⟨by omega⟩
  have hu : IsUnit (q : ZMod p) := (ZMod.isUnit_iff_coprime q p).mpr hcop.symm
  let u := hu.unit
  let a : ZMod p := (2 : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)
  have ha_mul : a * (q : ZMod p) = 2 := by
    change (2 : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (u : ZMod p) = 2
    rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  by_cases ha0 : a.val = 0
  · refine ⟨p - 1, by omega, (betaT_eq_p_iff hp hpq).mpr ?_⟩
    have ha_eq : a = 0 := by rw [← ZMod.natCast_zmod_val a, ha0, Nat.cast_zero]
    rw [ha_eq, zero_mul] at ha_mul
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by simpa using ha_mul.symm
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hp2 : p = 2 := by
      have := Nat.le_of_dvd (by norm_num) hdvd2
      omega
    subst hp2
    have : (2 - 1 + 1) * q - 2 = 2 * (q - 1) := by omega
    rw [this]; exact dvd_mul_right 2 _
  · refine ⟨a.val - 1, by have := a.val_lt; omega, (betaT_eq_p_iff hp hpq).mpr ?_⟩
    have hadd : a.val - 1 + 1 = a.val := by omega
    rw [hadd]
    have hge : 2 ≤ a.val * q := by
      have : 1 ≤ a.val := by omega
      nlinarith
    have hcast : (((a.val * q - 2 : ℕ) : ZMod p)) = 0 := by
      rw [Nat.cast_sub hge, Nat.cast_mul, ZMod.natCast_zmod_val, ha_mul]
      simp
    exact (ZMod.natCast_eq_zero_iff _ p).mp hcast

lemma st_unique {p q k1 k2 : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hk1 : k1 < p) (hk2 : k2 < p) (h1 : betaT p q k1 = p) (h2 : betaT p q k2 = p) :
    k1 = k2 := by
  have : NeZero p := ⟨by omega⟩
  have hd1 := (betaT_eq_p_iff hp hpq).mp h1
  have hd2 := (betaT_eq_p_iff hp hpq).mp h2
  have hz1 : (((k1 + 1) * q - 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd1
  have hz2 : (((k2 + 1) * q - 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd2
  have hge1 : 2 ≤ (k1 + 1) * q := by nlinarith
  have hge2 : 2 ≤ (k2 + 1) * q := by nlinarith
  rw [Nat.cast_sub hge1] at hz1
  rw [Nat.cast_sub hge2] at hz2
  have heq : (((k1 + 1) * q : ℕ) : ZMod p) = (((k2 + 1) * q : ℕ) : ZMod p) := by
    have h1' : (((k1 + 1) * q : ℕ) : ZMod p) = 2 := sub_eq_zero.mp hz1
    have h2' : (((k2 + 1) * q : ℕ) : ZMod p) = 2 := sub_eq_zero.mp hz2
    rw [h1', h2']
  rw [Nat.cast_mul, Nat.cast_mul] at heq
  have hu : IsUnit (q : ZMod p) := (ZMod.isUnit_iff_coprime q p).mpr hcop.symm
  have hcancel : ((k1 + 1 : ℕ) : ZMod p) = ((k2 + 1 : ℕ) : ZMod p) := hu.mul_right_cancel heq
  have hcancel' : (k1 : ZMod p) = (k2 : ZMod p) := by
    push_cast at hcancel
    exact add_right_cancel hcancel
  have hv := congrArg ZMod.val hcancel'
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2] at hv
  exact hv

/-- Terminal trunk index `st < p` with `betaT p q st = p`. -/
noncomputable def st (p q : ℕ) : ℕ :=
  if h : ∃ k < p, betaT p q k = p then Classical.choose h else 0

lemma st_lt {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q) :
    st p q < p := by
  simp only [st, exists_st hp hpq hcop, ↓reduceDIte]
  exact (Classical.choose_spec (exists_st hp hpq hcop)).1

lemma betaT_st {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q) :
    betaT p q (st p q) = p := by
  simp only [st, exists_st hp hpq hcop, ↓reduceDIte]
  exact (Classical.choose_spec (exists_st hp hpq hcop)).2

lemma betaT_lt_p_of_lt_st {p q k : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hk : k < st p q) : betaT p q k ≤ p - 1 := by
  have hle := (betaT_bounds (q := q) (k := k) hp).2
  have hne : betaT p q k ≠ p := by
    intro heq
    have hst := st_lt hp hpq hcop
    have hkeq := st_unique hp hpq hcop (by omega) hst heq (betaT_st hp hpq hcop)
    omega
  omega

/-! ### Root Slot Indexing -/

noncomputable def branchRoots (p q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (tx p q + 1), dB p q j

noncomputable def trunkRoots (p q : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (st p q + 1), dT p q k

noncomputable def krH2 (p q : ℕ) : ℕ :=
  branchRoots p q + trunkRoots p q

def offB (p q j : ℕ) : ℕ :=
  ∑ m ∈ Finset.range j, dB p q m

noncomputable def offT (p q k : ℕ) : ℕ :=
  branchRoots p q + ∑ m ∈ Finset.range k, dT p q m

noncomputable def slotB (p q j : ℕ) : Finset (Fin (krH2 p q)) :=
  Finset.univ.filter (fun i => offB p q j ≤ i.val ∧ i.val < offB p q j + dB p q j)

noncomputable def slotT (p q k : ℕ) : Finset (Fin (krH2 p q)) :=
  Finset.univ.filter (fun i => offT p q k ≤ i.val ∧ i.val < offT p q k + dT p q k)

lemma offB_add_dB_le {p q j : ℕ} (hj : j ≤ tx p q) :
    offB p q j + dB p q j ≤ branchRoots p q := by
  unfold offB branchRoots
  rw [← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

lemma offT_add_dT_le {p q k : ℕ} (hk : k ≤ st p q) :
    offT p q k + dT p q k ≤ krH2 p q := by
  unfold offT krH2 trunkRoots
  rw [add_assoc, ← Finset.sum_range_succ]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) _

lemma card_filter_interval_fin {N a d : ℕ} (h : a + d ≤ N) :
    (Finset.univ.filter (fun i : Fin N => a ≤ i.val ∧ i.val < a + d)).card = d := by
  have hbij : Finset.univ.filter (fun i : Fin N => a ≤ i.val ∧ i.val < a + d) =
      (Finset.range d).attach.image
        (fun m => (⟨a + m.1, by have := Finset.mem_range.mp m.2; omega⟩ : Fin N)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Fin.ext_iff]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨⟨i.val - a, Finset.mem_range.mpr (by omega)⟩, by dsimp only; omega⟩
    · rintro ⟨⟨m, hm⟩, hi⟩
      have hm' := Finset.mem_range.mp hm
      dsimp only at hi
      omega
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro ⟨m1, _⟩ ⟨m2, _⟩ heq
    simp only [Fin.ext_iff] at heq
    change a + m1 = a + m2 at heq
    exact Subtype.ext (Nat.add_left_cancel heq)

lemma card_slotB {p q j : ℕ} (hj : j ≤ tx p q) : (slotB p q j).card = dB p q j :=
  card_filter_interval_fin ((offB_add_dB_le hj).trans (Nat.le_add_right _ _))

lemma card_slotT {p q k : ℕ} (hk : k ≤ st p q) : (slotT p q k).card = dT p q k :=
  card_filter_interval_fin (offT_add_dT_le hk)

lemma disjoint_slotB {p q j1 j2 : ℕ} (hne : j1 ≠ j2) :
    Disjoint (slotB p q j1) (slotB p q j2) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [slotB, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : offB p q j1 + dB p q j1 ≤ offB p q j2 := by
      unfold offB; rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    omega
  · have hle : offB p q j2 + dB p q j2 ≤ offB p q j1 := by
      unfold offB; rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    omega

lemma disjoint_slotT {p q k1 k2 : ℕ} (hne : k1 ≠ k2) :
    Disjoint (slotT p q k1) (slotT p q k2) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [slotT, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : offT p q k1 + dT p q k1 ≤ offT p q k2 := by
      unfold offT; rw [add_assoc, ← Finset.sum_range_succ]
      exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) _
    omega
  · have hle : offT p q k2 + dT p q k2 ≤ offT p q k1 := by
      unfold offT; rw [add_assoc, ← Finset.sum_range_succ]
      exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) _
    omega

lemma disjoint_slotB_slotT {p q j k : ℕ} (hj : j ≤ tx p q) :
    Disjoint (slotB p q j) (slotT p q k) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [slotB, slotT, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  have hle1 : offB p q j + dB p q j ≤ branchRoots p q := offB_add_dB_le hj
  have hle2 : branchRoots p q ≤ offT p q k := Nat.le_add_right _ _
  omega

/-! ## Part 3: Finset Layer Definitions and First-Order Predicate `relPredH2` -/

/-- Base vertices `{r_0, ..., r_{kr-1}, z}` for a single-vertex branch. -/
def baseVerts1 {kr n : ℕ} (r : Fin kr → Fin n) (z : Fin n) : Finset (Fin n) :=
  (Finset.univ.image r) ∪ {z}

/-- Base vertices `{r_0, ..., r_{kr-1}, x, y}` for a pair `(x, y)`. -/
def baseVerts2 {kr n : ℕ} (r : Fin kr → Fin n) (x y : Fin n) : Finset (Fin n) :=
  (Finset.univ.image r) ∪ {x, y}

lemma baseVerts2_symm {kr n : ℕ} (r : Fin kr → Fin n) (x y : Fin n) :
    baseVerts2 r x y = baseVerts2 r y x := by
  unfold baseVerts2; ext z; simp; tauto

/-- Structurally recursive branch BFS state `(layer_j, baseVerts1 ∪ ⋃_{m ≤ j} layer_m)`. -/
noncomputable def layerBState (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (z : Fin n)
    (E : Finset (Sym2 (Fin n))) : ℕ → Finset (Fin n) × Finset (Fin n)
  | 0 =>
      let L0 := Finset.univ.filter fun w =>
        w ∉ baseVerts1 r z ∧ s(w, z) ∈ E ∧ ∀ i ∈ slotB p q 0, s(w, r i) ∈ E
      (L0, baseVerts1 r z ∪ L0)
  | j + 1 =>
      let stPrev := layerBState p q n r z E j
      let L := Finset.univ.filter fun w =>
        w ∉ stPrev.2 ∧ (∃ a ∈ stPrev.1, s(w, a) ∈ E) ∧ ∀ i ∈ slotB p q (j + 1), s(w, r i) ∈ E
      (L, stPrev.2 ∪ L)

/-- Branch BFS layer `j` from root vertex `z` using edge set `E`. -/
noncomputable def layerBSet (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (z : Fin n)
    (E : Finset (Sym2 (Fin n))) (j : ℕ) : Finset (Fin n) :=
  (layerBState p q n r z E j).1

/-- Vertices used in `baseVerts1 r z` and branch layers `0..j`. -/
noncomputable def usedB1 (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (z : Fin n)
    (E : Finset (Sym2 (Fin n))) (j : ℕ) : Finset (Fin n) :=
  (layerBState p q n r z E j).2

lemma usedB1_eq_biUnion (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (z : Fin n)
    (E : Finset (Sym2 (Fin n))) :
    ∀ j, usedB1 p q n r z E j =
      baseVerts1 r z ∪ (Finset.range (j + 1)).biUnion (fun m => layerBSet p q n r z E m)
  | 0 => by
      ext u
      simp [usedB1, layerBSet, layerBState]
  | j + 1 => by
      have ih := usedB1_eq_biUnion p q n r z E j
      change usedB1 p q n r z E j ∪ layerBSet p q n r z E (j + 1) = _
      rw [ih, Finset.union_assoc]
      congr 1; ext u
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro (⟨m, hm, h⟩ | h)
        · exact ⟨m, by omega, h⟩
        · exact ⟨j + 1, by omega, h⟩
      · rintro ⟨m, hm, h⟩
        by_cases hlt : m < j + 1
        · exact Or.inl ⟨m, hlt, h⟩
        · have hm' : m = j + 1 := by omega
          subst hm'; exact Or.inr h

lemma layerBSet_zero_eq (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (z : Fin n)
    (E : Finset (Sym2 (Fin n))) :
    layerBSet p q n r z E 0 = Finset.univ.filter (fun w =>
      w ∉ baseVerts1 r z ∧ s(w, z) ∈ E ∧ ∀ i ∈ slotB p q 0, s(w, r i) ∈ E) := rfl

lemma layerBSet_succ_eq (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (z : Fin n)
    (E : Finset (Sym2 (Fin n))) (j : ℕ) :
    layerBSet p q n r z E (j + 1) = Finset.univ.filter (fun w =>
      w ∉ usedB1 p q n r z E j ∧ (∃ a ∈ layerBSet p q n r z E j, s(w, a) ∈ E) ∧
      ∀ i ∈ slotB p q (j + 1), s(w, r i) ∈ E) := rfl

/-- Union of `baseVerts2 r x y` and all branch layers `0..tx` from `x` and `y`. -/
noncomputable def usedB2 (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (x y : Fin n)
    (E : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  baseVerts2 r x y ∪
    (Finset.range (tx p q + 1)).biUnion (fun m =>
      layerBSet p q n r x E m ∪ layerBSet p q n r y E m)

lemma usedB2_symm (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (x y : Fin n)
    (E : Finset (Sym2 (Fin n))) :
    usedB2 p q n r x y E = usedB2 p q n r y x E := by
  unfold usedB2
  rw [baseVerts2_symm]
  congr 1; ext u; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  exact exists_congr fun m => and_congr_right fun _ => or_comm

/-- Structurally recursive trunk BFS state `(trunk_k, usedB2 ∪ ⋃_{m ≤ k} trunk_m)`. -/
noncomputable def trunkState (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (x y : Fin n)
    (E : Finset (Sym2 (Fin n))) : ℕ → Finset (Fin n) × Finset (Fin n)
  | 0 =>
      let uB := usedB2 p q n r x y E
      let T0 := Finset.univ.filter fun u =>
        u ∉ uB ∧
        (∃ a ∈ layerBSet p q n r x E (tx p q), ∃ b ∈ layerBSet p q n r y E (tx p q),
          a ≠ b ∧ a ≠ y ∧ (∀ m < tx p q, a ∉ layerBSet p q n r y E m) ∧
          b ≠ x ∧ (∀ m < tx p q, b ∉ layerBSet p q n r x E m) ∧
          s(u, a) ∈ E ∧ s(u, b) ∈ E) ∧
        ∀ i ∈ slotT p q 0, s(u, r i) ∈ E
      (T0, uB ∪ T0)
  | k + 1 =>
      let stPrev := trunkState p q n r x y E k
      let T := Finset.univ.filter fun u =>
        u ∉ stPrev.2 ∧ (∃ a ∈ stPrev.1, s(u, a) ∈ E) ∧ ∀ i ∈ slotT p q (k + 1), s(u, r i) ∈ E
      (T, stPrev.2 ∪ T)

/-- Trunk BFS layer `k` for pair `(x, y)` using edge set `E`. -/
noncomputable def trunkSet (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (x y : Fin n)
    (E : Finset (Sym2 (Fin n))) (k : ℕ) : Finset (Fin n) :=
  (trunkState p q n r x y E k).1

noncomputable def usedT1 (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (x y : Fin n)
    (E : Finset (Sym2 (Fin n))) (k : ℕ) : Finset (Fin n) :=
  (trunkState p q n r x y E k).2

lemma usedT1_eq_biUnion (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (x y : Fin n)
    (E : Finset (Sym2 (Fin n))) :
    ∀ k, usedT1 p q n r x y E k =
      usedB2 p q n r x y E ∪ (Finset.range (k + 1)).biUnion (fun m => trunkSet p q n r x y E m)
  | 0 => by
      ext u
      simp [usedT1, trunkSet, trunkState]
  | k + 1 => by
      have ih := usedT1_eq_biUnion p q n r x y E k
      change usedT1 p q n r x y E k ∪ trunkSet p q n r x y E (k + 1) = _
      rw [ih, Finset.union_assoc]
      congr 1; ext u
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro (⟨m, hm, h⟩ | h)
        · exact ⟨m, by omega, h⟩
        · exact ⟨k + 1, by omega, h⟩
      · rintro ⟨m, hm, h⟩
        by_cases hlt : m < k + 1
        · exact Or.inl ⟨m, hlt, h⟩
        · have hm' : m = k + 1 := by omega
          subst hm'; exact Or.inr h

lemma trunkSet_zero_eq (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (x y : Fin n)
    (E : Finset (Sym2 (Fin n))) :
    trunkSet p q n r x y E 0 = Finset.univ.filter (fun u =>
      u ∉ usedB2 p q n r x y E ∧
      (∃ a ∈ layerBSet p q n r x E (tx p q), ∃ b ∈ layerBSet p q n r y E (tx p q),
        a ≠ b ∧ a ≠ y ∧ (∀ m < tx p q, a ∉ layerBSet p q n r y E m) ∧
        b ≠ x ∧ (∀ m < tx p q, b ∉ layerBSet p q n r x E m) ∧
        s(u, a) ∈ E ∧ s(u, b) ∈ E) ∧
      ∀ i ∈ slotT p q 0, s(u, r i) ∈ E) := rfl

lemma trunkSet_succ_eq (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (x y : Fin n)
    (E : Finset (Sym2 (Fin n))) (k : ℕ) :
    trunkSet p q n r x y E (k + 1) = Finset.univ.filter (fun u =>
      u ∉ usedT1 p q n r x y E k ∧ (∃ a ∈ trunkSet p q n r x y E k, s(u, a) ∈ E) ∧
      ∀ i ∈ slotT p q (k + 1), s(u, r i) ∈ E) := rfl

lemma trunkState_symm (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (x y : Fin n)
    (E : Finset (Sym2 (Fin n))) :
    ∀ k, trunkState p q n r x y E k = trunkState p q n r y x E k
  | 0 => by
      dsimp only [trunkState]
      have hT : (Finset.univ.filter fun u =>
          u ∉ usedB2 p q n r x y E ∧
          (∃ a ∈ layerBSet p q n r x E (tx p q), ∃ b ∈ layerBSet p q n r y E (tx p q),
            a ≠ b ∧ a ≠ y ∧ (∀ m < tx p q, a ∉ layerBSet p q n r y E m) ∧
            b ≠ x ∧ (∀ m < tx p q, b ∉ layerBSet p q n r x E m) ∧
            s(u, a) ∈ E ∧ s(u, b) ∈ E) ∧
          ∀ i ∈ slotT p q 0, s(u, r i) ∈ E) =
        (Finset.univ.filter fun u =>
          u ∉ usedB2 p q n r y x E ∧
          (∃ a ∈ layerBSet p q n r y E (tx p q), ∃ b ∈ layerBSet p q n r x E (tx p q),
            a ≠ b ∧ a ≠ x ∧ (∀ m < tx p q, a ∉ layerBSet p q n r x E m) ∧
            b ≠ y ∧ (∀ m < tx p q, b ∉ layerBSet p q n r y E m) ∧
            s(u, a) ∈ E ∧ s(u, b) ∈ E) ∧
          ∀ i ∈ slotT p q 0, s(u, r i) ∈ E) := by
        rw [usedB2_symm]; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ => and_congr_left fun _ => ?_
        constructor
        · rintro ⟨a, ha, b, hb, hne, hay, ham, hbx, hbm, hua, hub⟩
          exact ⟨b, hb, a, ha, hne.symm, hbx, hbm, hay, ham, hub, hua⟩
        · rintro ⟨b, hb, a, ha, hne, hbx, hbm, hay, ham, hub, hua⟩
          exact ⟨a, ha, b, hb, hne.symm, hay, ham, hbx, hbm, hua, hub⟩
      rw [hT, usedB2_symm]
  | k + 1 => by
      dsimp only [trunkState]
      rw [trunkState_symm p q n r x y E k]

lemma trunkSet_symm (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (x y : Fin n)
    (E : Finset (Sym2 (Fin n))) (k : ℕ) :
    trunkSet p q n r x y E k = trunkSet p q n r y x E k :=
  congrArg Prod.fst (trunkState_symm p q n r x y E k)

/-! ### First-Order Definability (`layerBPred`, `trunkPred`, `relPredH2`) -/

lemma mem_edgeFinset_iff {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    s(u, v) ∈ edgeFinset n G ↔ G.Adj u v := by
  simp only [edgeFinset, Finset.mem_filter, allEdges, Finset.mem_univ, true_and,
    SimpleGraph.mem_edgeSet]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨G.ne_of_adj h, h⟩

/-- First-order definable predicate for `w ∈ layerBSet p q n r z (edgeFinset n G) j`,
with variables `(r_0, ..., r_{kr-1}, z, w)`. -/
noncomputable def layerBPred (p q : ℕ) : ℕ → DefPred (krH2 p q + 2)
  | 0 =>
      let kr := krH2 p q
      let iz : Fin (kr + 2) := (Fin.last kr).castSucc
      let iw : Fin (kr + 2) := Fin.last (kr + 1)
      let notR : DefPred (kr + 2) :=
        DefPred.finAnd (m := kr) fun i => (DefPred.eq iw i.castSucc.castSucc).not
      let adjSlot : DefPred (kr + 2) :=
        DefPred.finAnd (m := kr) fun i =>
          if i ∈ slotB p q 0 then DefPred.adj iw i.castSucc.castSucc else DefPred.top
      (notR.and ((DefPred.eq iw iz).not)).and ((DefPred.adj iw iz).and adjSlot)
  | j + 1 =>
      let kr := krH2 p q
      let iz : Fin (kr + 2) := (Fin.last kr).castSucc
      let iw : Fin (kr + 2) := Fin.last (kr + 1)
      let notR : DefPred (kr + 2) :=
        DefPred.finAnd (m := kr) fun i => (DefPred.eq iw i.castSucc.castSucc).not
      let notPrev : DefPred (kr + 2) :=
        DefPred.finAnd (m := j + 1) fun m => (layerBPred p q m.val).not
      let prevLift : DefPred (kr + 2 + 1) :=
        (layerBPred p q j).relabel (fun t : Fin (kr + 2) =>
          if h : t.val < kr + 1 then ⟨t.val, by omega⟩ else Fin.last (kr + 2))
      let exPrev : DefPred (kr + 2) :=
        (prevLift.and (DefPred.adj iw.castSucc (Fin.last (kr + 2)))).ex
      let adjSlot : DefPred (kr + 2) :=
        DefPred.finAnd (m := kr) fun i =>
          if i ∈ slotB p q (j + 1) then DefPred.adj iw i.castSucc.castSucc else DefPred.top
      ((notR.and ((DefPred.eq iw iz).not)).and notPrev).and (exPrev.and adjSlot)

lemma snoc_relabel_layerB {kr n : ℕ} (r : Fin kr → Fin n) (z w a : Fin n) :
    (Fin.snoc (Fin.snoc (Fin.snoc r z) w) a ∘
      fun t : Fin (kr + 2) =>
        if h : t.val < kr + 1 then (⟨t.val, by omega⟩ : Fin (kr + 2 + 1))
        else Fin.last (kr + 2)) = Fin.snoc (Fin.snoc r z) a := by
  ext t
  simp only [Function.comp_apply]
  by_cases ht1 : t.val < kr
  · have hlt : t.val < kr + 1 := by omega
    simp only [hlt, ↓reduceDIte]
    have h1 : (⟨t.val, by omega⟩ : Fin (kr + 2 + 1)) =
        (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc.castSucc := rfl
    have h2 : t = (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc := rfl
    rw [h1]; conv_rhs => rw [h2]
    simp only [Fin.snoc_castSucc]
  · by_cases ht2 : t.val = kr
    · have hlt : t.val < kr + 1 := by omega
      simp only [hlt, ↓reduceDIte]
      have h1 : (⟨t.val, by omega⟩ : Fin (kr + 2 + 1)) =
          (Fin.last kr).castSucc.castSucc := by ext; simp [ht2]
      have h2 : t = (Fin.last kr).castSucc := by ext; simp [ht2]
      rw [h1]; conv_rhs => rw [h2]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    · have hnlt : ¬ t.val < kr + 1 := by omega
      simp only [hnlt, ↓reduceDIte]
      have h2 : t = Fin.last (kr + 1) := by ext; simp; omega
      conv_rhs => rw [h2]
      simp only [Fin.snoc_last]

lemma layerBPred_iff {p q n : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin (krH2 p q) → Fin n) (z w : Fin n) :
    ∀ j, (layerBPred p q j).pred n G (Fin.snoc (Fin.snoc r z) w) ↔
      w ∈ layerBSet p q n r z (edgeFinset n G) j
  | 0 => by
      rw [layerBSet_zero_eq, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, baseVerts1, Finset.mem_union, Finset.mem_image,
        Finset.mem_singleton, not_or, not_exists, mem_edgeFinset_iff]
      simp only [layerBPred, DefPred.and, DefPred.not, DefPred.eq, DefPred.adj, DefPred.finAnd,
        DefPred.top, Fin.snoc_last, Fin.snoc_castSucc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨⟨fun i h => h1 i h.symm, h2⟩, h3, fun i hi => ?_⟩
        have := h4 i
        simp only [hi, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc] at this
        exact this
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨⟨fun i h => h1 i h.symm, h2⟩, h3, fun i => ?_⟩
        by_cases hi : i ∈ slotB p q 0
        · simp only [hi, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc]; exact h4 i hi
        · simp only [hi, ↓reduceIte]
  | j + 1 => by
      have ih : ∀ m ≤ j, ∀ w' : Fin n,
          (layerBPred p q m).pred n G (Fin.snoc (Fin.snoc r z) w') ↔
            w' ∈ layerBSet p q n r z (edgeFinset n G) m := fun m _ w' =>
        layerBPred_iff G r z w' m
      rw [layerBSet_succ_eq, Finset.mem_filter, usedB1_eq_biUnion]
      simp only [Finset.mem_univ, true_and, baseVerts1, Finset.mem_union, Finset.mem_image,
        Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_range, not_or, not_exists, not_and,
        mem_edgeFinset_iff]
      simp only [layerBPred, DefPred.and, DefPred.not, DefPred.eq, DefPred.adj, DefPred.finAnd,
        DefPred.top, DefPred.ex, DefPred.relabel, Fin.snoc_last, Fin.snoc_castSucc]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hnotp⟩, ⟨a, ha_prev, hwa⟩, hslot⟩
        refine ⟨⟨⟨fun i h => h1 i h.symm, h2⟩, fun m hm => ?_⟩, ?_, ?_⟩
        · exact fun hmem => hnotp ⟨m, hm⟩ ((ih m (by omega) w).mpr hmem)
        · rw [snoc_relabel_layerB] at ha_prev
          exact ⟨a, (ih j le_rfl a).mp ha_prev, hwa⟩
        · intro i hi; have := hslot i
          simp only [hi, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc] at this
          exact this
      · rintro ⟨⟨⟨h1, h2⟩, hnotp⟩, ⟨a, ha_prev, hwa⟩, hslot⟩
        refine ⟨⟨⟨fun i h => h1 i h.symm, h2⟩, fun m => ?_⟩, ?_, ?_⟩
        · exact fun hmem => hnotp m.val m.isLt ((ih m.val (by omega) w).mp hmem)
        · refine ⟨a, ?_, hwa⟩
          rw [snoc_relabel_layerB]
          exact (ih j le_rfl a).mpr ha_prev
        · intro i
          by_cases hi : i ∈ slotB p q (j + 1)
          · simp only [hi, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc]; exact hslot i hi
          · simp only [hi, ↓reduceIte]

/-- First-order definable predicate for `u ∈ trunkSet p q n r x y (edgeFinset n G) k`,
with variables `(r_0, ..., r_{kr-1}, x, y, u)`. -/
noncomputable def trunkPred (p q : ℕ) : ℕ → DefPred (krH2 p q + 3)
  | 0 =>
      let kr := krH2 p q
      let ix : Fin (kr + 3) := (Fin.last kr).castSucc.castSucc
      let iy : Fin (kr + 3) := (Fin.last (kr + 1)).castSucc
      let iu : Fin (kr + 3) := Fin.last (kr + 2)
      let notBase : DefPred (kr + 3) :=
        ((DefPred.finAnd (m := kr) fun i => (DefPred.eq iu i.castSucc.castSucc.castSucc).not).and
          (DefPred.eq iu ix).not).and (DefPred.eq iu iy).not
      let mapX : Fin (kr + 2) → Fin (kr + 3) := fun t =>
        if h : t.val < kr then ⟨t.val, by omega⟩
        else if t.val = kr then ix else iu
      let mapY : Fin (kr + 2) → Fin (kr + 3) := fun t =>
        if h : t.val < kr then ⟨t.val, by omega⟩
        else if t.val = kr then iy else iu
      let notB : DefPred (kr + 3) :=
        DefPred.finAnd (m := tx p q + 1) fun m =>
          (((layerBPred p q m.val).relabel mapX).not).and (((layerBPred p q m.val).relabel mapY).not)
      let mapXa2 : Fin (kr + 2) → Fin (kr + 3 + 1 + 1) := fun t =>
        if h : t.val < kr then ⟨t.val, by omega⟩
        else if t.val = kr then ix.castSucc.castSucc else (Fin.last (kr + 3)).castSucc
      let mapYb2 : Fin (kr + 2) → Fin (kr + 3 + 1 + 1) := fun t =>
        if h : t.val < kr then ⟨t.val, by omega⟩
        else if t.val = kr then iy.castSucc.castSucc else Fin.last (kr + 3 + 1)
      let mapYa2 : Fin (kr + 2) → Fin (kr + 3 + 1 + 1) := fun t =>
        if h : t.val < kr then ⟨t.val, by omega⟩
        else if t.val = kr then iy.castSucc.castSucc else (Fin.last (kr + 3)).castSucc
      let mapXb2 : Fin (kr + 2) → Fin (kr + 3 + 1 + 1) := fun t =>
        if h : t.val < kr then ⟨t.val, by omega⟩
        else if t.val = kr then ix.castSucc.castSucc else Fin.last (kr + 3 + 1)
      let freshA : DefPred (kr + 3 + 1 + 1) :=
        (DefPred.eq (Fin.last (kr + 3)).castSucc iy.castSucc.castSucc).not.and
          (DefPred.finAnd (m := tx p q) fun m => ((layerBPred p q m.val).relabel mapYa2).not)
      let freshB : DefPred (kr + 3 + 1 + 1) :=
        (DefPred.eq (Fin.last (kr + 3 + 1)) ix.castSucc.castSucc).not.and
          (DefPred.finAnd (m := tx p q) fun m => ((layerBPred p q m.val).relabel mapXb2).not)
      let exXY : DefPred (kr + 3) :=
        (((((((layerBPred p q (tx p q)).relabel mapXa2).and
          ((layerBPred p q (tx p q)).relabel mapYb2)).and
          (DefPred.eq (Fin.last (kr + 3)).castSucc (Fin.last (kr + 3 + 1))).not).and
          (freshA.and freshB)).and
          ((DefPred.adj iu.castSucc.castSucc (Fin.last (kr + 3)).castSucc).and
          (DefPred.adj iu.castSucc.castSucc (Fin.last (kr + 3 + 1))))).ex).ex
      let adjSlot : DefPred (kr + 3) :=
        DefPred.finAnd (m := kr) fun i =>
          if i ∈ slotT p q 0 then DefPred.adj iu i.castSucc.castSucc.castSucc else DefPred.top
      (notBase.and notB).and (exXY.and adjSlot)
  | k + 1 =>
      let kr := krH2 p q
      let ix : Fin (kr + 3) := (Fin.last kr).castSucc.castSucc
      let iy : Fin (kr + 3) := (Fin.last (kr + 1)).castSucc
      let iu : Fin (kr + 3) := Fin.last (kr + 2)
      let notBase : DefPred (kr + 3) :=
        ((DefPred.finAnd (m := kr) fun i => (DefPred.eq iu i.castSucc.castSucc.castSucc).not).and
          (DefPred.eq iu ix).not).and (DefPred.eq iu iy).not
      let mapX : Fin (kr + 2) → Fin (kr + 3) := fun t =>
        if h : t.val < kr then ⟨t.val, by omega⟩
        else if t.val = kr then ix else iu
      let mapY : Fin (kr + 2) → Fin (kr + 3) := fun t =>
        if h : t.val < kr then ⟨t.val, by omega⟩
        else if t.val = kr then iy else iu
      let notB : DefPred (kr + 3) :=
        DefPred.finAnd (m := tx p q + 1) fun m =>
          (((layerBPred p q m.val).relabel mapX).not).and (((layerBPred p q m.val).relabel mapY).not)
      let notT : DefPred (kr + 3) :=
        DefPred.finAnd (m := k + 1) fun m => (trunkPred p q m.val).not
      let prevLift : DefPred (kr + 3 + 1) :=
        (trunkPred p q k).relabel (fun t : Fin (kr + 3) =>
          if h : t.val < kr + 2 then ⟨t.val, by omega⟩ else Fin.last (kr + 3))
      let exPrev : DefPred (kr + 3) :=
        (prevLift.and (DefPred.adj iu.castSucc (Fin.last (kr + 3)))).ex
      let adjSlot : DefPred (kr + 3) :=
        DefPred.finAnd (m := kr) fun i =>
          if i ∈ slotT p q (k + 1) then DefPred.adj iu i.castSucc.castSucc.castSucc else DefPred.top
      ((notBase.and notB).and notT).and (exPrev.and adjSlot)

lemma snoc_relabel_trunkX {kr n : ℕ} (r : Fin kr → Fin n) (x y w : Fin n) :
    (Fin.snoc (Fin.snoc (Fin.snoc r x) y) w ∘
      fun t : Fin (kr + 2) =>
        if h : t.val < kr then (⟨t.val, by omega⟩ : Fin (kr + 3))
        else if t.val = kr then (Fin.last kr).castSucc.castSucc
        else Fin.last (kr + 2)) = Fin.snoc (Fin.snoc r x) w := by
  funext t; simp only [Function.comp_apply]
  by_cases ht1 : t.val < kr
  · simp only [ht1, ↓reduceDIte]
    have h1 : (⟨t.val, by omega⟩ : Fin (kr + 3)) = (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc.castSucc := rfl
    have h2 : t = (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc := rfl
    rw [h1]; conv_rhs => rw [h2]
    simp only [Fin.snoc_castSucc]
  · simp only [ht1, ↓reduceDIte]
    by_cases ht2 : t.val = kr
    · simp only [ht2, ↓reduceIte]
      have h2 : t = (Fin.last kr).castSucc := by ext; simp [ht2]
      conv_rhs => rw [h2]
      simp [Fin.snoc]
    · simp only [ht2, ↓reduceIte]
      have h2 : t = Fin.last (kr + 1) := by ext; simp; omega
      conv_rhs => rw [h2]
      simp [Fin.snoc]

lemma snoc_relabel_trunkY {kr n : ℕ} (r : Fin kr → Fin n) (x y w : Fin n) :
    (Fin.snoc (Fin.snoc (Fin.snoc r x) y) w ∘
      fun t : Fin (kr + 2) =>
        if h : t.val < kr then (⟨t.val, by omega⟩ : Fin (kr + 3))
        else if t.val = kr then (Fin.last (kr + 1)).castSucc
        else Fin.last (kr + 2)) = Fin.snoc (Fin.snoc r y) w := by
  funext t; simp only [Function.comp_apply]
  by_cases ht1 : t.val < kr
  · simp only [ht1, ↓reduceDIte]
    have h1 : (⟨t.val, by omega⟩ : Fin (kr + 3)) = (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc.castSucc := rfl
    have h2 : t = (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc := rfl
    rw [h1]; conv_rhs => rw [h2]
    simp only [Fin.snoc_castSucc]
  · simp only [ht1, ↓reduceDIte]
    by_cases ht2 : t.val = kr
    · simp only [ht2, ↓reduceIte]
      have h2 : t = (Fin.last kr).castSucc := by ext; simp [ht2]
      conv_rhs => rw [h2]
      simp [Fin.snoc]
    · simp only [ht2, ↓reduceIte]
      have h2 : t = Fin.last (kr + 1) := by ext; simp; omega
      conv_rhs => rw [h2]
      simp [Fin.snoc]

lemma snoc_relabel_trunkXa2 {kr n : ℕ} (r : Fin kr → Fin n) (x y u a b : Fin n) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc r x) y) u) a) b ∘
      fun t : Fin (kr + 2) =>
        if h : t.val < kr then (⟨t.val, by omega⟩ : Fin (kr + 3 + 1 + 1))
        else if t.val = kr then (Fin.last kr).castSucc.castSucc.castSucc.castSucc
        else (Fin.last (kr + 3)).castSucc) = Fin.snoc (Fin.snoc r x) a := by
  funext t; simp only [Function.comp_apply]
  by_cases ht1 : t.val < kr
  · simp only [ht1, ↓reduceDIte]
    have h1 : (⟨t.val, by omega⟩ : Fin (kr + 3 + 1 + 1)) =
        (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc.castSucc.castSucc.castSucc := rfl
    have h2 : t = (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc := rfl
    rw [h1]; conv_rhs => rw [h2]
    simp only [Fin.snoc_castSucc]
  · simp only [ht1, ↓reduceDIte]
    by_cases ht2 : t.val = kr
    · simp only [ht2, ↓reduceIte]
      have h2 : t = (Fin.last kr).castSucc := by ext; simp [ht2]
      conv_rhs => rw [h2]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    · simp only [ht2, ↓reduceIte]
      have h2 : t = Fin.last (kr + 1) := by ext; simp; omega
      conv_rhs => rw [h2]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]

lemma snoc_relabel_trunkYa2 {kr n : ℕ} (r : Fin kr → Fin n) (x y u a b : Fin n) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc r x) y) u) a) b ∘
      fun t : Fin (kr + 2) =>
        if h : t.val < kr then (⟨t.val, by omega⟩ : Fin (kr + 3 + 1 + 1))
        else if t.val = kr then (Fin.last (kr + 1)).castSucc.castSucc.castSucc
        else Fin.last (kr + 3 + 1)) = Fin.snoc (Fin.snoc r y) b := by
  funext t; simp only [Function.comp_apply]
  by_cases ht1 : t.val < kr
  · simp only [ht1, ↓reduceDIte]
    have h1 : (⟨t.val, by omega⟩ : Fin (kr + 3 + 1 + 1)) =
        (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc.castSucc.castSucc.castSucc := rfl
    have h2 : t = (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc := rfl
    rw [h1]; conv_rhs => rw [h2]
    simp only [Fin.snoc_castSucc]
  · simp only [ht1, ↓reduceDIte]
    by_cases ht2 : t.val = kr
    · simp only [ht2, ↓reduceIte]
      have h2 : t = (Fin.last kr).castSucc := by ext; simp [ht2]
      conv_rhs => rw [h2]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    · simp only [ht2, ↓reduceIte]
      have h2 : t = Fin.last (kr + 1) := by ext; simp; omega
      conv_rhs => rw [h2]
      simp only [Fin.snoc_last]

lemma snoc_relabel_trunkYa2' {kr n : ℕ} (r : Fin kr → Fin n) (x y u a b : Fin n) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc r x) y) u) a) b ∘
      fun t : Fin (kr + 2) =>
        if h : t.val < kr then (⟨t.val, by omega⟩ : Fin (kr + 3 + 1 + 1))
        else if t.val = kr then (Fin.last (kr + 1)).castSucc.castSucc.castSucc
        else (Fin.last (kr + 3)).castSucc) = Fin.snoc (Fin.snoc r y) a := by
  funext t; simp only [Function.comp_apply]
  by_cases ht1 : t.val < kr
  · simp only [ht1, ↓reduceDIte]
    have h1 : (⟨t.val, by omega⟩ : Fin (kr + 3 + 1 + 1)) =
        (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc.castSucc.castSucc.castSucc := rfl
    have h2 : t = (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc := rfl
    rw [h1]; conv_rhs => rw [h2]
    simp only [Fin.snoc_castSucc]
  · simp only [ht1, ↓reduceDIte]
    by_cases ht2 : t.val = kr
    · simp only [ht2, ↓reduceIte]
      have h2 : t = (Fin.last kr).castSucc := by ext; simp [ht2]
      conv_rhs => rw [h2]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    · simp only [ht2, ↓reduceIte]
      have h2 : t = Fin.last (kr + 1) := by ext; simp; omega
      conv_rhs => rw [h2]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]

lemma snoc_relabel_trunkXb2' {kr n : ℕ} (r : Fin kr → Fin n) (x y u a b : Fin n) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc r x) y) u) a) b ∘
      fun t : Fin (kr + 2) =>
        if h : t.val < kr then (⟨t.val, by omega⟩ : Fin (kr + 3 + 1 + 1))
        else if t.val = kr then (Fin.last kr).castSucc.castSucc.castSucc.castSucc
        else Fin.last (kr + 3 + 1)) = Fin.snoc (Fin.snoc r x) b := by
  funext t; simp only [Function.comp_apply]
  by_cases ht1 : t.val < kr
  · simp only [ht1, ↓reduceDIte]
    have h1 : (⟨t.val, by omega⟩ : Fin (kr + 3 + 1 + 1)) =
        (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc.castSucc.castSucc.castSucc := rfl
    have h2 : t = (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc := rfl
    rw [h1]; conv_rhs => rw [h2]
    simp only [Fin.snoc_castSucc]
  · simp only [ht1, ↓reduceDIte]
    by_cases ht2 : t.val = kr
    · simp only [ht2, ↓reduceIte]
      have h2 : t = (Fin.last kr).castSucc := by ext; simp [ht2]
      conv_rhs => rw [h2]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    · simp only [ht2, ↓reduceIte]
      have h2 : t = Fin.last (kr + 1) := by ext; simp; omega
      conv_rhs => rw [h2]
      simp only [Fin.snoc_last]

lemma snoc_relabel_trunkPrev {kr n : ℕ} (r : Fin kr → Fin n) (x y u a : Fin n) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc r x) y) u) a ∘
      fun t : Fin (kr + 3) =>
        if h : t.val < kr + 2 then (⟨t.val, by omega⟩ : Fin (kr + 3 + 1))
        else Fin.last (kr + 3)) = Fin.snoc (Fin.snoc (Fin.snoc r x) y) a := by
  ext t; simp only [Function.comp_apply]
  by_cases ht1 : t.val < kr
  · have hlt : t.val < kr + 2 := by omega
    simp only [hlt, ↓reduceDIte]
    have h1 : (⟨t.val, by omega⟩ : Fin (kr + 3 + 1)) = (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc.castSucc.castSucc := rfl
    have h2 : t = (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc.castSucc := rfl
    rw [h1]; conv_rhs => rw [h2]
    simp only [Fin.snoc_castSucc]
  · by_cases ht2 : t.val = kr
    · have hlt : t.val < kr + 2 := by omega
      simp only [hlt, ↓reduceDIte]
      have h1 : (⟨t.val, by omega⟩ : Fin (kr + 3 + 1)) = (Fin.last kr).castSucc.castSucc.castSucc := by ext; simp [ht2]
      have h2 : t = (Fin.last kr).castSucc.castSucc := by ext; simp [ht2]
      rw [h1]; conv_rhs => rw [h2]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    · by_cases ht3 : t.val = kr + 1
      · have hlt : t.val < kr + 2 := by omega
        simp only [hlt, ↓reduceDIte]
        have h1 : (⟨t.val, by omega⟩ : Fin (kr + 3 + 1)) = (Fin.last (kr + 1)).castSucc.castSucc := by ext; simp [ht3]
        have h2 : t = (Fin.last (kr + 1)).castSucc := by ext; simp [ht3]
        rw [h1]; conv_rhs => rw [h2]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      · have hnlt : ¬ t.val < kr + 2 := by omega
        simp only [hnlt, ↓reduceDIte]
        have h2 : t = Fin.last (kr + 2) := by ext; simp; omega
        conv_rhs => rw [h2]
        simp only [Fin.snoc_last]

lemma trunkPred_iff {p q n : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin (krH2 p q) → Fin n) (x y u : Fin n) :
    ∀ k, (trunkPred p q k).pred n G (Fin.snoc (Fin.snoc (Fin.snoc r x) y) u) ↔
      u ∈ trunkSet p q n r x y (edgeFinset n G) k
  | 0 => by
      rw [trunkSet_zero_eq, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, usedB2, baseVerts2, Finset.mem_union, Finset.mem_image,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_range,
        not_or, not_exists, not_and, mem_edgeFinset_iff]
      simp only [trunkPred, DefPred.and, DefPred.not, DefPred.eq, DefPred.adj, DefPred.finAnd,
        DefPred.top, DefPred.ex, DefPred.relabel, Fin.snoc_last, Fin.snoc_castSucc]
      constructor
      · rintro ⟨⟨⟨⟨hR, hX⟩, hY⟩, hnotB⟩, ⟨a, b, ⟨⟨⟨⟨ha, hb⟩, hne⟩, ⟨hay, ham⟩, ⟨hbx, hbm⟩⟩, hua, hub⟩⟩, hslot⟩
        refine ⟨⟨⟨fun i h => hR i h.symm, hX, hY⟩, fun m hm => ?_⟩, ?_, ?_⟩
        · have hm' := hnotB ⟨m, hm⟩
          rw [snoc_relabel_trunkX, snoc_relabel_trunkY, layerBPred_iff, layerBPred_iff] at hm'
          exact hm'
        · rw [snoc_relabel_trunkXa2, layerBPred_iff] at ha
          rw [snoc_relabel_trunkYa2, layerBPred_iff] at hb
          refine ⟨a, ha, b, hb, hne, hay, fun m hm => ?_, hbx, fun m hm => ?_, hua, hub⟩
          · have h := ham ⟨m, hm⟩; rw [snoc_relabel_trunkYa2', layerBPred_iff] at h; exact h
          · have h := hbm ⟨m, hm⟩; rw [snoc_relabel_trunkXb2', layerBPred_iff] at h; exact h
        · intro i hi; have := hslot i
          simp only [hi, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc] at this
          exact this
      · rintro ⟨⟨⟨hR, hX, hY⟩, hnotB⟩, ⟨a, ha, b, hb, hne, hay, ham, hbx, hbm, hua, hub⟩, hslot⟩
        refine ⟨⟨⟨⟨fun i h => hR i h.symm, hX⟩, hY⟩, fun m => ?_⟩, ?_, ?_⟩
        · rw [snoc_relabel_trunkX, snoc_relabel_trunkY, layerBPred_iff, layerBPred_iff]
          exact hnotB m.val m.isLt
        · refine ⟨a, b, ⟨⟨⟨⟨?_, ?_⟩, hne⟩, ⟨hay, fun m => ?_⟩, ⟨hbx, fun m => ?_⟩⟩, hua, hub⟩⟩
          · rw [snoc_relabel_trunkXa2, layerBPred_iff]; exact ha
          · rw [snoc_relabel_trunkYa2, layerBPred_iff]; exact hb
          · rw [snoc_relabel_trunkYa2', layerBPred_iff]; exact ham m.val m.isLt
          · rw [snoc_relabel_trunkXb2', layerBPred_iff]; exact hbm m.val m.isLt
        · intro i
          by_cases hi : i ∈ slotT p q 0
          · simp only [hi, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc]; exact hslot i hi
          · simp only [hi, ↓reduceIte]
  | k + 1 => by
      have ih : ∀ m ≤ k, ∀ u' : Fin n,
          (trunkPred p q m).pred n G (Fin.snoc (Fin.snoc (Fin.snoc r x) y) u') ↔
            u' ∈ trunkSet p q n r x y (edgeFinset n G) m := fun m _ u' =>
        trunkPred_iff G r x y u' m
      rw [trunkSet_succ_eq, Finset.mem_filter, usedT1_eq_biUnion]
      simp only [Finset.mem_univ, true_and, usedB2, baseVerts2, Finset.mem_union, Finset.mem_image,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_range,
        not_or, not_exists, not_and, mem_edgeFinset_iff]
      simp only [trunkPred, DefPred.and, DefPred.not, DefPred.eq, DefPred.adj, DefPred.finAnd,
        DefPred.top, DefPred.ex, DefPred.relabel, Fin.snoc_last, Fin.snoc_castSucc]
      constructor
      · rintro ⟨⟨⟨⟨⟨hR, hX⟩, hY⟩, hnotB⟩, hnotT⟩, ⟨a, ha, hua⟩, hslot⟩
        refine ⟨⟨⟨⟨fun i h => hR i h.symm, hX, hY⟩, fun m hm => ?_⟩, fun m hm => ?_⟩, ?_, ?_⟩
        · have hm' := hnotB ⟨m, hm⟩
          rw [snoc_relabel_trunkX, snoc_relabel_trunkY, layerBPred_iff, layerBPred_iff] at hm'
          exact hm'
        · exact fun hmem => hnotT ⟨m, hm⟩ ((ih m (by omega) u).mpr hmem)
        · rw [snoc_relabel_trunkPrev] at ha; exact ⟨a, (ih k le_rfl a).mp ha, hua⟩
        · intro i hi; have := hslot i
          simp only [hi, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc] at this
          exact this
      · rintro ⟨⟨⟨⟨hR, hX, hY⟩, hnotB⟩, hnotT⟩, ⟨a, ha, hua⟩, hslot⟩
        refine ⟨⟨⟨⟨⟨fun i h => hR i h.symm, hX⟩, hY⟩, fun m => ?_⟩, fun m => ?_⟩, ?_, ?_⟩
        · rw [snoc_relabel_trunkX, snoc_relabel_trunkY, layerBPred_iff, layerBPred_iff]
          exact hnotB m.val m.isLt
        · exact fun hmem => hnotT m.val m.isLt ((ih m.val (by omega) u).mp hmem)
        · refine ⟨a, ?_, hua⟩; rw [snoc_relabel_trunkPrev]; exact (ih k le_rfl a).mpr ha
        · intro i
          by_cases hi : i ∈ slotT p q (k + 1)
          · simp only [hi, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc]; exact hslot i hi
          · simp only [hi, ↓reduceIte]

/-- First-order definable relation `relPredH2 p q : DefPred (krH2 p q + 3)` for `H2`:
`evalRel (relPredH2 p q) G r v x y ↔ ∃ u ∈ trunkSet p q n r x y (edgeFinset n G) (st p q), G.Adj u v`. -/
noncomputable def relPredH2 (p q : ℕ) : DefPred (krH2 p q + 3) :=
  let kr := krH2 p q
  let iv : Fin (kr + 3 + 1) := (Fin.last kr).castSucc.castSucc.castSucc
  let ix : Fin (kr + 3 + 1) := (Fin.last (kr + 1)).castSucc.castSucc
  let iy : Fin (kr + 3 + 1) := (Fin.last (kr + 2)).castSucc
  let iu : Fin (kr + 3 + 1) := Fin.last (kr + 3)
  let mapT : Fin (kr + 3) → Fin (kr + 3 + 1) := fun t =>
    if h : t.val < kr then ⟨t.val, by omega⟩
    else if t.val = kr then ix
    else if t.val = kr + 1 then iy
    else iu
  (((trunkPred p q (st p q)).relabel mapT).and (DefPred.adj iu iv)).ex

lemma snoc_relabel_relH2 {kr n : ℕ} (r : Fin kr → Fin n) (v x y u : Fin n) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc r v) x) y) u ∘
      fun t : Fin (kr + 3) =>
        if h : t.val < kr then (⟨t.val, by omega⟩ : Fin (kr + 3 + 1))
        else if t.val = kr then (Fin.last (kr + 1)).castSucc.castSucc
        else if t.val = kr + 1 then (Fin.last (kr + 2)).castSucc
        else Fin.last (kr + 3)) = Fin.snoc (Fin.snoc (Fin.snoc r x) y) u := by
  funext t; simp only [Function.comp_apply]
  by_cases ht1 : t.val < kr
  · simp only [ht1, ↓reduceDIte]
    have h1 : (⟨t.val, by omega⟩ : Fin (kr + 3 + 1)) = (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc.castSucc.castSucc := rfl
    have h2 : t = (⟨t.val, ht1⟩ : Fin kr).castSucc.castSucc.castSucc := rfl
    rw [h1]; conv_rhs => rw [h2]
    simp only [Fin.snoc_castSucc]
  · simp only [ht1, ↓reduceDIte]
    by_cases ht2 : t.val = kr
    · simp only [ht2, ↓reduceIte]
      have h2 : t = (Fin.last kr).castSucc.castSucc := by ext; simp [ht2]
      conv_rhs => rw [h2]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    · simp only [ht2, ↓reduceIte]
      by_cases ht3 : t.val = kr + 1
      · simp only [ht3, ↓reduceIte]
        have h2 : t = (Fin.last (kr + 1)).castSucc := by ext; simp [ht3]
        conv_rhs => rw [h2]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [Fin.snoc_castSucc, Fin.snoc_last]
      · simp only [ht3, ↓reduceIte]
        have h2 : t = Fin.last (kr + 2) := by ext; simp; omega
        conv_rhs => rw [h2]; simp only [Fin.snoc_last]
        exact Fin.snoc_last _ _

lemma evalRel_relPredH2 {p q n : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin (krH2 p q) → Fin n) (v x y : Fin n) :
    evalRel (relPredH2 p q) G r v x y ↔
      ∃ u ∈ trunkSet p q n r x y (edgeFinset n G) (st p q), G.Adj u v := by
  simp only [evalRel, relPredH2, DefPred.ex, DefPred.and, DefPred.relabel, DefPred.adj,
    Fin.snoc_last, Fin.snoc_castSucc]
  refine exists_congr fun u => and_congr_left fun _ => ?_
  rw [snoc_relabel_relH2]
  exact trunkPred_iff G r x y u (st p q)

lemma evalRel_relPredH2_symm {p q n : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin (krH2 p q) → Fin n) (v x y : Fin n) :
    evalRel (relPredH2 p q) G r v x y ↔ evalRel (relPredH2 p q) G r v y x := by
  rw [evalRel_relPredH2, evalRel_relPredH2, trunkSet_symm]

/-! ## Part 4: Edge-Invariance and Self-Consistency Lemmas -/

/-- Helper: edges between two vertex sets `A` and `B` inside `allEdges n`. -/
def crossCut (n : ℕ) (A B : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (allEdges n).filter fun e => ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)

lemma crossCut_subset_allEdges (n : ℕ) (A B : Finset (Fin n)) :
    crossCut n A B ⊆ allEdges n := Finset.filter_subset _ _

lemma mem_crossCut_iff {n : ℕ} {A B : Finset (Fin n)} {u v : Fin n} (huv : u ≠ v) :
    s(u, v) ∈ crossCut n A B ↔ (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B) := by
  simp only [crossCut, Finset.mem_filter, allEdges, Finset.mem_univ, true_and,
    Sym2.mk_isDiag_iff, huv, not_false_eq_true, Sym2.eq_iff]
  constructor
  · rintro ⟨a, ha, b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact ⟨u, hu, v, hv, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, hv, u, hu, Or.inr ⟨rfl, rfl⟩⟩

lemma layerBSet_disjoint_baseVerts1 {p q n : ℕ} (r : Fin (krH2 p q) → Fin n) (z : Fin n)
    (E : Finset (Sym2 (Fin n))) :
    ∀ j, Disjoint (layerBSet p q n r z E j) (baseVerts1 r z)
  | 0 => by
      rw [Finset.disjoint_left]; intro w hw
      rw [layerBSet_zero_eq] at hw
      exact (Finset.mem_filter.mp hw).2.1
  | j + 1 => by
      rw [Finset.disjoint_left]; intro w hw hz
      rw [layerBSet_succ_eq] at hw
      have h := (Finset.mem_filter.mp hw).2.1
      rw [usedB1_eq_biUnion] at h
      exact h (Finset.mem_union_left _ hz)

lemma layerBSet_disjoint_lt {p q n : ℕ} (r : Fin (krH2 p q) → Fin n) (z : Fin n)
    (E : Finset (Sym2 (Fin n))) {m j : ℕ} (hmj : m < j) :
    Disjoint (layerBSet p q n r z E j) (layerBSet p q n r z E m) := by
  cases j with
  | zero => omega
  | succ j' =>
      rw [Finset.disjoint_left]; intro w hw hm
      rw [layerBSet_succ_eq] at hw
      have h := (Finset.mem_filter.mp hw).2.1
      rw [usedB1_eq_biUnion] at h
      exact h (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hmj, hm⟩))

lemma trunkSet_disjoint_usedB2 {p q n : ℕ} (r : Fin (krH2 p q) → Fin n) (x y : Fin n)
    (E : Finset (Sym2 (Fin n))) :
    ∀ k, Disjoint (trunkSet p q n r x y E k) (usedB2 p q n r x y E)
  | 0 => by
      rw [Finset.disjoint_left]; intro u hu
      rw [trunkSet_zero_eq] at hu
      exact (Finset.mem_filter.mp hu).2.1
  | k + 1 => by
      rw [Finset.disjoint_left]; intro u hu hB
      rw [trunkSet_succ_eq] at hu
      have h := (Finset.mem_filter.mp hu).2.1
      rw [usedT1_eq_biUnion] at h
      exact h (Finset.mem_union_left _ hB)

lemma layerBSet_congr_of_agree {p q n : ℕ} (r : Fin (krH2 p q) → Fin n) (z : Fin n)
    (E1 E2 : Finset (Sym2 (Fin n))) :
    ∀ j,
      (∀ w, s(w, z) ∈ E1 ↔ s(w, z) ∈ E2) →
      (∀ m ≤ j, ∀ i ∈ slotB p q m, ∀ w, s(w, r i) ∈ E1 ↔ s(w, r i) ∈ E2) →
      (∀ m < j, ∀ a ∈ layerBSet p q n r z E1 m, ∀ w, s(w, a) ∈ E1 ↔ s(w, a) ∈ E2) →
      ∀ m ≤ j, layerBSet p q n r z E1 m = layerBSet p q n r z E2 m
  | 0, hz, hslot, _, m, hm => by
      have hm0 : m = 0 := by omega
      subst hm0
      rw [layerBSet_zero_eq, layerBSet_zero_eq]
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hz w]
      exact and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun i hi => hslot 0 le_rfl i hi w
  | j + 1, hz, hslot, hprev, m, hm => by
      have ih : ∀ m' ≤ j, layerBSet p q n r z E1 m' = layerBSet p q n r z E2 m' :=
        layerBSet_congr_of_agree r z E1 E2 j hz
          (fun m' hm' => hslot m' (by omega))
          (fun m' hm' => hprev m' (by omega))
      by_cases hmj : m ≤ j
      · exact ih m hmj
      · have hmeq : m = j + 1 := by omega
        subst hmeq
        rw [layerBSet_succ_eq, layerBSet_succ_eq]
        have hused : usedB1 p q n r z E1 j = usedB1 p q n r z E2 j := by
          rw [usedB1_eq_biUnion, usedB1_eq_biUnion]; congr 1
          refine Finset.biUnion_congr rfl fun m' hm' => ih m' (by have := Finset.mem_range.mp hm'; omega)
        rw [hused, ← ih j le_rfl]
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ => and_congr ?_ ?_
        · exact exists_congr fun a => and_congr_right fun ha => hprev j (by omega) a ha w
        · exact forall₂_congr fun i hi => hslot (j + 1) le_rfl i hi w

lemma trunkSet_congr_of_agree {p q n : ℕ} (r : Fin (krH2 p q) → Fin n) (x y : Fin n)
    (E1 E2 : Finset (Sym2 (Fin n)))
    (hB_x : ∀ m ≤ tx p q, layerBSet p q n r x E1 m = layerBSet p q n r x E2 m)
    (hB_y : ∀ m ≤ tx p q, layerBSet p q n r y E1 m = layerBSet p q n r y E2 m)
    (hB_tx_x : ∀ a ∈ layerBSet p q n r x E1 (tx p q), ∀ u, s(u, a) ∈ E1 ↔ s(u, a) ∈ E2)
    (hB_tx_y : ∀ b ∈ layerBSet p q n r y E1 (tx p q), ∀ u, s(u, b) ∈ E1 ↔ s(u, b) ∈ E2) :
    ∀ k,
      (∀ m ≤ k, ∀ i ∈ slotT p q m, ∀ u, s(u, r i) ∈ E1 ↔ s(u, r i) ∈ E2) →
      (∀ m < k, ∀ a ∈ trunkSet p q n r x y E1 m, ∀ u, s(u, a) ∈ E1 ↔ s(u, a) ∈ E2) →
      ∀ m ≤ k, trunkSet p q n r x y E1 m = trunkSet p q n r x y E2 m := by
  have husedB : usedB2 p q n r x y E1 = usedB2 p q n r x y E2 := by
    unfold usedB2; congr 1
    refine Finset.biUnion_congr rfl fun m hm => by
      have hm' := Finset.mem_range.mp hm
      rw [hB_x m (by omega), hB_y m (by omega)]
  intro k
  induction k with
  | zero =>
      intro hslot _ m hm
      have hm0 : m = 0 := by omega
      subst hm0
      rw [trunkSet_zero_eq, trunkSet_zero_eq, husedB, ← hB_x (tx p q) le_rfl, ← hB_y (tx p q) le_rfl]
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun _ => and_congr ?_ ?_
      · exact exists_congr fun a => and_congr_right fun ha =>
          exists_congr fun b => and_congr_right fun hb =>
            and_congr_right fun _ => and_congr_right fun _ =>
              and_congr (forall₂_congr fun m hm => by rw [hB_y m (by omega)])
                (and_congr_right fun _ =>
                  and_congr (forall₂_congr fun m hm => by rw [hB_x m (by omega)])
                    (and_congr (hB_tx_x a ha u) (hB_tx_y b hb u)))
      · exact forall₂_congr fun i hi => hslot 0 le_rfl i hi u
  | succ k ih =>
      intro hslot hprev m hm
      have ih' := ih (fun m' hm' => hslot m' (by omega)) (fun m' hm' => hprev m' (by omega))
      by_cases hmk : m ≤ k
      · exact ih' m hmk
      · have hmeq : m = k + 1 := by omega
        subst hmeq
        rw [trunkSet_succ_eq, trunkSet_succ_eq]
        have husedT : usedT1 p q n r x y E1 k = usedT1 p q n r x y E2 k := by
          rw [usedT1_eq_biUnion, usedT1_eq_biUnion, husedB]; congr 1
          refine Finset.biUnion_congr rfl fun m' hm' => ih' m' (by have := Finset.mem_range.mp hm'; omega)
        rw [husedT, ← ih' k le_rfl]
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ => and_congr ?_ ?_
        · exact exists_congr fun a => and_congr_right fun ha => hprev k (by omega) a ha u
        · exact forall₂_congr fun i hi => hslot (k + 1) le_rfl i hi u

/-! ### Self-Consistency for Single-Vertex Branch Cut (`cutB1`) -/

/-- Cut for exposing branch layer `j + 1` of a single vertex `z`:
edges between `Fin n \ usedB1 j` and `layerBSet j ∪ r '' slotB (j + 1)`. -/
noncomputable def cutB1 (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (z : Fin n) (j : ℕ)
    (E : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  crossCut n (Finset.univ \ usedB1 p q n r z E j)
    (layerBSet p q n r z E j ∪ (slotB p q (j + 1)).image r)

lemma cutB1_selfConsistent {p q n : ℕ} (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (z : Fin n) (hz : ∀ i, r i ≠ z) (j : ℕ) :
    ∀ E, ∀ E' ⊆ cutB1 p q n r z j E,
      (∀ m ≤ j, layerBSet p q n r z ((E \ cutB1 p q n r z j E) ∪ E') m =
        layerBSet p q n r z E m) ∧
      cutB1 p q n r z j ((E \ cutB1 p q n r z j E) ∪ E') = cutB1 p q n r z j E := by
  intro E E' hE'
  set U := cutB1 p q n r z j E
  set E2 := (E \ U) ∪ E'
  have hagree_notU : ∀ e, e ∉ U → (e ∈ E ↔ e ∈ E2) := by
    intro e he
    simp only [E2, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h => Or.inl ⟨h, he⟩, fun h => h.elim And.left (fun h' => absurd (hE' h') he)⟩
  have hU_not_z : ∀ w, s(w, z) ∉ U := by
    intro w hmem
    obtain ⟨a, ha, b, hb, heq⟩ := (Finset.mem_filter.mp hmem).2
    rw [Sym2.eq_iff] at heq
    have hz_in_used : z ∈ usedB1 p q n r z E j := by
      rw [usedB1_eq_biUnion]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self z))
    have hz_not_B : z ∉ layerBSet p q n r z E j ∪ (slotB p q (j + 1)).image r := by
      intro hzB
      rcases Finset.mem_union.mp hzB with hz1 | hz2
      · exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r z E j) hz1
          (Finset.mem_union_right _ (Finset.mem_singleton_self z))
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz2
        exact hz i hi
    rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hz_not_B hb
    · exact (Finset.mem_sdiff.mp ha).2 hz_in_used
  have hU_not_slot : ∀ m ≤ j, ∀ i ∈ slotB p q m, ∀ w, s(w, r i) ∉ U := by
    intro m hm i hi w hmem
    obtain ⟨a, ha, b, hb, heq⟩ := (Finset.mem_filter.mp hmem).2
    have hri_used : r i ∈ usedB1 p q n r z E j := by
      rw [usedB1_eq_biUnion]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
    have hri_not_B : r i ∉ layerBSet p q n r z E j ∪ (slotB p q (j + 1)).image r := by
      intro hriB
      rcases Finset.mem_union.mp hriB with h1 | h2
      · exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r z E j) h1
          (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
      · obtain ⟨i', hi', hreq⟩ := Finset.mem_image.mp h2
        have heqi : i' = i := hr hreq
        subst heqi
        exact Finset.disjoint_left.mp (disjoint_slotB (by omega : m ≠ j + 1)) hi hi'
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hri_not_B hb
    · exact (Finset.mem_sdiff.mp ha).2 hri_used
  have hU_not_prev : ∀ m < j, ∀ v ∈ layerBSet p q n r z E m, ∀ w, s(w, v) ∉ U := by
    intro m hm v hv w hmem
    obtain ⟨a, ha, b, hb, heq⟩ := (Finset.mem_filter.mp hmem).2
    have hv_used : v ∈ usedB1 p q n r z E j := by
      rw [usedB1_eq_biUnion]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), hv⟩)
    have hv_not_B : v ∉ layerBSet p q n r z E j ∪ (slotB p q (j + 1)).image r := by
      intro hvB
      rcases Finset.mem_union.mp hvB with h1 | h2
      · exact Finset.disjoint_left.mp (layerBSet_disjoint_lt r z E hm) h1 hv
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r z E m) hv
          (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hv_not_B hb
    · exact (Finset.mem_sdiff.mp ha).2 hv_used
  have hlayers := layerBSet_congr_of_agree r z E E2 j
    (fun w => hagree_notU _ (hU_not_z w))
    (fun m hm i hi w => hagree_notU _ (hU_not_slot m hm i hi w))
    (fun m hm v hv w => hagree_notU _ (hU_not_prev m hm v hv w))
  refine ⟨fun m hm => (hlayers m hm).symm, ?_⟩
  have hused : usedB1 p q n r z E2 j = usedB1 p q n r z E j := by
    rw [usedB1_eq_biUnion, usedB1_eq_biUnion]; congr 1
    refine Finset.biUnion_congr rfl fun m hm => (hlayers m (by have := Finset.mem_range.mp hm; omega)).symm
  show crossCut n (Finset.univ \ usedB1 p q n r z E2 j)
      (layerBSet p q n r z E2 j ∪ (slotB p q (j + 1)).image r) =
    crossCut n (Finset.univ \ usedB1 p q n r z E j)
      (layerBSet p q n r z E j ∪ (slotB p q (j + 1)).image r)
  rw [hused, (hlayers j le_rfl).symm]

/-! ### Self-Consistency for Family Cuts (`allUsedBF`, `allUsedTF`, `cutBF`, `cutTF0`, `cutTFStep`, `cutIsoV`) -/

/-- Support vertex set of `(r, F)`: all roots `r i` and all endpoints of edges in `F`. -/
def suppVertsF {kr n : ℕ} (r : Fin kr → Fin n) (F : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  (Finset.univ.image r) ∪ F.biUnion (fun e => Finset.univ.filter (fun v => v ∈ e))

/-- Endpoint vertex set of `F` alone (excluding roots `r`). -/
def endVertsF {n : ℕ} (F : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  F.biUnion (fun e => Finset.univ.filter (fun v => v ∈ e))

lemma card_endVertsF_le {n : ℕ} (F : Finset (Sym2 (Fin n))) :
    (endVertsF F).card ≤ 2 * F.card := by
  calc (endVertsF F).card
    _ ≤ ∑ e ∈ F, (Finset.univ.filter (fun v : Fin n => v ∈ e)).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ F, 2 := by
        refine Finset.sum_le_sum fun e _ => ?_
        induction e using Sym2.ind with
        | _ a b =>
          have hsub : Finset.univ.filter (fun v : Fin n => v ∈ s(a, b)) ⊆ {a, b} := by
            intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at hv
            simp [hv]
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
    _ = 2 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma card_suppVertsF_le {kr n : ℕ} (r : Fin kr → Fin n) (F : Finset (Sym2 (Fin n))) :
    (suppVertsF r F).card ≤ kr + 2 * F.card := by
  unfold suppVertsF
  calc ((Finset.univ.image r) ∪ endVertsF F).card
    _ ≤ (Finset.univ.image r).card + (endVertsF F).card := Finset.card_union_le _ _
    _ ≤ kr + 2 * F.card := Nat.add_le_add
        (Finset.card_image_le.trans (by simp)) (card_endVertsF_le F)

/-- All branch vertices used up to layer `j - 1` across all endpoints `z ∈ endVertsF F`
(`j = 0` gives `suppVertsF r F`). -/
noncomputable def allUsedBF (p q n : ℕ) (r : Fin (krH2 p q) → Fin n)
    (F : Finset (Sym2 (Fin n))) (E : Finset (Sym2 (Fin n))) : ℕ → Finset (Fin n)
  | 0 => suppVertsF r F
  | j + 1 => suppVertsF r F ∪
      (endVertsF F).biUnion (fun z =>
        (Finset.range (j + 1)).biUnion (fun m => layerBSet p q n r z E m))

/-- Pair-indexed `trunkSet` for `e ∈ F` (well-defined by symmetry `trunkSet_symm`). -/
noncomputable def trunkSetSym2 (p q n : ℕ) (r : Fin (krH2 p q) → Fin n)
    (e : Sym2 (Fin n)) (E : Finset (Sym2 (Fin n))) (k : ℕ) : Finset (Fin n) :=
  Sym2.lift ⟨fun x y => trunkSet p q n r x y E k, fun x y => trunkSet_symm p q n r x y E k⟩ e

lemma trunkSetSym2_mk (p q n : ℕ) (r : Fin (krH2 p q) → Fin n) (x y : Fin n)
    (E : Finset (Sym2 (Fin n))) (k : ℕ) :
    trunkSetSym2 p q n r s(x, y) E k = trunkSet p q n r x y E k := rfl

/-- All branch + trunk vertices used up to trunk layer `k - 1` (`k = 0` gives all branch vertices `0..tx`). -/
noncomputable def allUsedTF (p q n : ℕ) (r : Fin (krH2 p q) → Fin n)
    (F : Finset (Sym2 (Fin n))) (E : Finset (Sym2 (Fin n))) : ℕ → Finset (Fin n)
  | 0 => allUsedBF p q n r F E (tx p q + 1)
  | k + 1 => allUsedBF p q n r F E (tx p q + 1) ∪
      F.biUnion (fun e => (Finset.range (k + 1)).biUnion (fun m => trunkSetSym2 p q n r e E m))

/-- Family branch cut at step `j` (`0 ≤ j < tx`):
edges between `Fin n \ allUsedBF (j + 1)` and `(allUsedBF (j + 1) \ allUsedBF j) ∪ r '' slotB (j + 1)`. -/
noncomputable def cutBF (p q n : ℕ) (r : Fin (krH2 p q) → Fin n)
    (F : Finset (Sym2 (Fin n))) (j : ℕ) (E : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  crossCut n (Finset.univ \ allUsedBF p q n r F E (j + 1))
    ((allUsedBF p q n r F E (j + 1) \ allUsedBF p q n r F E j) ∪ (slotB p q (j + 1)).image r)

/-- Family join cut (`trunkSet ... 0`):
edges between `Fin n \ allUsedBF (tx + 1)` and `(allUsedBF (tx + 1) \ allUsedBF tx) ∪ r '' slotT 0`. -/
noncomputable def cutTF0 (p q n : ℕ) (r : Fin (krH2 p q) → Fin n)
    (F : Finset (Sym2 (Fin n))) (E : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  crossCut n (Finset.univ \ allUsedBF p q n r F E (tx p q + 1))
    ((allUsedBF p q n r F E (tx p q + 1) \ allUsedBF p q n r F E (tx p q)) ∪ (slotT p q 0).image r)

/-- Family trunk step cut (`trunkSet ... (k + 1)`):
edges between `Fin n \ allUsedTF (k + 1)` and `(allUsedTF (k + 1) \ allUsedTF k) ∪ r '' slotT (k + 1)`. -/
noncomputable def cutTFStep (p q n : ℕ) (r : Fin (krH2 p q) → Fin n)
    (F : Finset (Sym2 (Fin n))) (k : ℕ) (E : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  crossCut n (Finset.univ \ allUsedTF p q n r F E (k + 1))
    ((allUsedTF p q n r F E (k + 1) \ allUsedTF p q n r F E k) ∪ (slotT p q (k + 1)).image r)

lemma allUsedBF_mono (p q n : ℕ) (r : Fin (krH2 p q) → Fin n)
    (F : Finset (Sym2 (Fin n))) (E : Finset (Sym2 (Fin n))) {j1 j2 : ℕ} (h : j1 ≤ j2) :
    allUsedBF p q n r F E j1 ⊆ allUsedBF p q n r F E j2 := by
  cases j1 with
  | zero =>
      cases j2 with
      | zero => exact Finset.Subset.refl _
      | succ j2' => exact Finset.subset_union_left
  | succ j1' =>
      cases j2 with
      | zero => omega
      | succ j2' =>
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact Finset.mem_union_left _ h1
          · refine Finset.mem_union_right _ ?_
            obtain ⟨z, hz, hu'⟩ := Finset.mem_biUnion.mp h2
            obtain ⟨m, hm, hum⟩ := Finset.mem_biUnion.mp hu'
            exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_biUnion.mpr
              ⟨m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega), hum⟩⟩

lemma allUsedTF_mono (p q n : ℕ) (r : Fin (krH2 p q) → Fin n)
    (F : Finset (Sym2 (Fin n))) (E : Finset (Sym2 (Fin n))) {k1 k2 : ℕ} (h : k1 ≤ k2) :
    allUsedTF p q n r F E k1 ⊆ allUsedTF p q n r F E k2 := by
  cases k1 with
  | zero =>
      cases k2 with
      | zero => exact Finset.Subset.refl _
      | succ k2' => exact Finset.subset_union_left
  | succ k1' =>
      cases k2 with
      | zero => omega
      | succ k2' =>
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact Finset.mem_union_left _ h1
          · refine Finset.mem_union_right _ ?_
            obtain ⟨e, he, hu'⟩ := Finset.mem_biUnion.mp h2
            obtain ⟨m, hm, hum⟩ := Finset.mem_biUnion.mp hu'
            exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_biUnion.mpr
              ⟨m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega), hum⟩⟩

/-- Helper: an edge `s(w, v)` is not in `crossCut n (univ \ A) ((A \ B) ∪ R)` whenever
`v ∈ A`, `v ∈ B`, and `v ∉ R`. -/
lemma not_mem_crossCut_of_mem_both {n : ℕ} {A B R : Finset (Fin n)} {v w : Fin n}
    (hvA : v ∈ A) (hvB : v ∈ B) (hvR : v ∉ R) :
    s(w, v) ∉ crossCut n (Finset.univ \ A) ((A \ B) ∪ R) := by
  intro hmem
  obtain ⟨a, ha, b, hb, heq⟩ := (Finset.mem_filter.mp hmem).2
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · rcases Finset.mem_union.mp hb with hb1 | hb2
    · exact (Finset.mem_sdiff.mp hb1).2 hvB
    · exact hvR hb2
  · exact (Finset.mem_sdiff.mp ha).2 hvA

lemma cutBF_selfConsistent {p q n : ℕ} (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (F : Finset (Sym2 (Fin n))) (hFr : ∀ e ∈ F, ∀ i, r i ∉ e) (j : ℕ) :
    ∀ E, ∀ E' ⊆ cutBF p q n r F j E,
      (∀ z ∈ endVertsF F, ∀ m ≤ j,
        layerBSet p q n r z ((E \ cutBF p q n r F j E) ∪ E') m = layerBSet p q n r z E m) ∧
      cutBF p q n r F j ((E \ cutBF p q n r F j E) ∪ E') = cutBF p q n r F j E := by
  intro E E' hE'
  set U := cutBF p q n r F j E
  set E2 := (E \ U) ∪ E'
  have hagree : ∀ e, e ∉ U → (e ∈ E ↔ e ∈ E2) := fun e he => by
    simp only [E2, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h => Or.inl ⟨h, he⟩, fun h => h.elim And.left (fun h' => absurd (hE' h') he)⟩
  have hsub0 : suppVertsF r F ⊆ allUsedBF p q n r F E j := allUsedBF_mono p q n r F E (Nat.zero_le j)
  have hsub1 : allUsedBF p q n r F E j ⊆ allUsedBF p q n r F E (j + 1) :=
    allUsedBF_mono p q n r F E (Nat.le_succ j)
  have hlayers : ∀ z ∈ endVertsF F, ∀ m ≤ j,
      layerBSet p q n r z E m = layerBSet p q n r z E2 m := by
    intro z hz
    have hz_supp : z ∈ suppVertsF r F := Finset.mem_union_right _ hz
    have hz_not_R : z ∉ (slotB p q (j + 1)).image r := by
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      obtain ⟨e, he, hze⟩ := Finset.mem_biUnion.mp hz
      exact hFr e he i (hi ▸ (Finset.mem_filter.mp hze).2)
    refine layerBSet_congr_of_agree r z E E2 j ?_ ?_ ?_
    · intro w
      exact hagree _ (not_mem_crossCut_of_mem_both (hsub1 (hsub0 hz_supp)) (hsub0 hz_supp) hz_not_R)
    · intro m hm i hi w
      have hri_supp : r i ∈ suppVertsF r F :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i))
      have hri_not_R : r i ∉ (slotB p q (j + 1)).image r := by
        intro hmem; obtain ⟨i', hi', heq⟩ := Finset.mem_image.mp hmem
        have := hr heq; subst this
        exact Finset.disjoint_left.mp (disjoint_slotB (by omega : m ≠ j + 1)) hi hi'
      exact hagree _ (not_mem_crossCut_of_mem_both (hsub1 (hsub0 hri_supp)) (hsub0 hri_supp) hri_not_R)
    · intro m hm a ha w
      have ha_in_j : a ∈ allUsedBF p q n r F E j := by
        cases j with
        | zero => omega
        | succ j' =>
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨z, hz, Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm, ha⟩⟩)
      have ha_not_R : a ∉ (slotB p q (j + 1)).image r := by
        intro hmem; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
        exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r z E m) ha
          (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
      exact hagree _ (not_mem_crossCut_of_mem_both (hsub1 ha_in_j) ha_in_j ha_not_R)
  refine ⟨fun z hz m hm => (hlayers z hz m hm).symm, ?_⟩
  have hused_eq : ∀ t ≤ j + 1, allUsedBF p q n r F E2 t = allUsedBF p q n r F E t := by
    intro t ht
    cases t with
    | zero => rfl
    | succ t' =>
        simp only [allUsedBF]; congr 1
        refine Finset.biUnion_congr rfl fun z hz => Finset.biUnion_congr rfl fun m hm => ?_
        exact (hlayers z hz m (by have := Finset.mem_range.mp hm; omega)).symm
  show crossCut n (Finset.univ \ allUsedBF p q n r F E2 (j + 1))
      ((allUsedBF p q n r F E2 (j + 1) \ allUsedBF p q n r F E2 j) ∪ (slotB p q (j + 1)).image r) =
    crossCut n (Finset.univ \ allUsedBF p q n r F E (j + 1))
      ((allUsedBF p q n r F E (j + 1) \ allUsedBF p q n r F E j) ∪ (slotB p q (j + 1)).image r)
  rw [hused_eq (j + 1) le_rfl, hused_eq j (Nat.le_succ j)]

lemma cutTF0_selfConsistent {p q n : ℕ} (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (F : Finset (Sym2 (Fin n))) (hFr : ∀ e ∈ F, ∀ i, r i ∉ e) :
    ∀ E, ∀ E' ⊆ cutTF0 p q n r F E,
      (∀ z ∈ endVertsF F, ∀ m ≤ tx p q,
        layerBSet p q n r z ((E \ cutTF0 p q n r F E) ∪ E') m = layerBSet p q n r z E m) ∧
      cutTF0 p q n r F ((E \ cutTF0 p q n r F E) ∪ E') = cutTF0 p q n r F E := by
  intro E E' hE'
  set U := cutTF0 p q n r F E
  set E2 := (E \ U) ∪ E'
  have hagree : ∀ e, e ∉ U → (e ∈ E ↔ e ∈ E2) := fun e he => by
    simp only [E2, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h => Or.inl ⟨h, he⟩, fun h => h.elim And.left (fun h' => absurd (hE' h') he)⟩
  have hsub0 : suppVertsF r F ⊆ allUsedBF p q n r F E (tx p q) :=
    allUsedBF_mono p q n r F E (Nat.zero_le _)
  have hsub1 : allUsedBF p q n r F E (tx p q) ⊆ allUsedBF p q n r F E (tx p q + 1) :=
    allUsedBF_mono p q n r F E (Nat.le_succ _)
  have hlayers : ∀ z ∈ endVertsF F, ∀ m ≤ tx p q,
      layerBSet p q n r z E m = layerBSet p q n r z E2 m := by
    intro z hz
    have hz_supp : z ∈ suppVertsF r F := Finset.mem_union_right _ hz
    have hz_not_R : z ∉ (slotT p q 0).image r := by
      intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      obtain ⟨e, he, hze⟩ := Finset.mem_biUnion.mp hz
      exact hFr e he i (hi ▸ (Finset.mem_filter.mp hze).2)
    refine layerBSet_congr_of_agree r z E E2 (tx p q) ?_ ?_ ?_
    · intro w
      exact hagree _ (not_mem_crossCut_of_mem_both (hsub1 (hsub0 hz_supp)) (hsub0 hz_supp) hz_not_R)
    · intro m hm i hi w
      have hri_supp : r i ∈ suppVertsF r F :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i))
      have hri_not_R : r i ∉ (slotT p q 0).image r := by
        intro hmem; obtain ⟨i', hi', heq⟩ := Finset.mem_image.mp hmem
        have := hr heq; subst this
        exact Finset.disjoint_left.mp (disjoint_slotB_slotT hm) hi hi'
      exact hagree _ (not_mem_crossCut_of_mem_both (hsub1 (hsub0 hri_supp)) (hsub0 hri_supp) hri_not_R)
    · intro m hm a ha w
      have ha_in : a ∈ allUsedBF p q n r F E (tx p q) := by
        cases htx : tx p q with
        | zero => omega
        | succ t' =>
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨z, hz, Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), ha⟩⟩)
      have ha_not_R : a ∉ (slotT p q 0).image r := by
        intro hmem; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
        exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r z E m) ha
          (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
      exact hagree _ (not_mem_crossCut_of_mem_both (hsub1 ha_in) ha_in ha_not_R)
  refine ⟨fun z hz m hm => (hlayers z hz m hm).symm, ?_⟩
  have hused_eq : ∀ t ≤ tx p q + 1, allUsedBF p q n r F E2 t = allUsedBF p q n r F E t := by
    intro t ht
    cases t with
    | zero => rfl
    | succ t' =>
        simp only [allUsedBF]; congr 1
        refine Finset.biUnion_congr rfl fun z hz => Finset.biUnion_congr rfl fun m hm => ?_
        exact (hlayers z hz m (by have := Finset.mem_range.mp hm; omega)).symm
  show crossCut n (Finset.univ \ allUsedBF p q n r F E2 (tx p q + 1))
      ((allUsedBF p q n r F E2 (tx p q + 1) \ allUsedBF p q n r F E2 (tx p q)) ∪ (slotT p q 0).image r) =
    crossCut n (Finset.univ \ allUsedBF p q n r F E (tx p q + 1))
      ((allUsedBF p q n r F E (tx p q + 1) \ allUsedBF p q n r F E (tx p q)) ∪ (slotT p q 0).image r)
  rw [hused_eq (tx p q + 1) le_rfl, hused_eq (tx p q) (Nat.le_succ _)]

lemma cutTFStep_selfConsistent {p q n : ℕ} (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (F : Finset (Sym2 (Fin n))) (hFr : ∀ e ∈ F, ∀ i, r i ∉ e) (k : ℕ) :
    ∀ E, ∀ E' ⊆ cutTFStep p q n r F k E,
      (∀ z ∈ endVertsF F, ∀ m ≤ tx p q,
        layerBSet p q n r z ((E \ cutTFStep p q n r F k E) ∪ E') m = layerBSet p q n r z E m) ∧
      (∀ e ∈ F, ∀ m ≤ k,
        trunkSetSym2 p q n r e ((E \ cutTFStep p q n r F k E) ∪ E') m = trunkSetSym2 p q n r e E m) ∧
      cutTFStep p q n r F k ((E \ cutTFStep p q n r F k E) ∪ E') = cutTFStep p q n r F k E := by
  intro E E' hE'
  set U := cutTFStep p q n r F k E
  set E2 := (E \ U) ∪ E'
  have hagree : ∀ e, e ∉ U → (e ∈ E ↔ e ∈ E2) := fun e he => by
    simp only [E2, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h => Or.inl ⟨h, he⟩, fun h => h.elim And.left (fun h' => absurd (hE' h') he)⟩
  have hsubB : allUsedBF p q n r F E (tx p q + 1) ⊆ allUsedTF p q n r F E k :=
    allUsedTF_mono p q n r F E (Nat.zero_le k)
  have hsub0 : suppVertsF r F ⊆ allUsedTF p q n r F E k :=
    (allUsedBF_mono p q n r F E (Nat.zero_le _)).trans hsubB
  have hsub1 : allUsedTF p q n r F E k ⊆ allUsedTF p q n r F E (k + 1) :=
    allUsedTF_mono p q n r F E (Nat.le_succ k)
  have hlayers : ∀ z ∈ endVertsF F, ∀ m ≤ tx p q,
      layerBSet p q n r z E m = layerBSet p q n r z E2 m := by
    intro z hz
    have hz_supp : z ∈ suppVertsF r F := Finset.mem_union_right _ hz
    have hz_not_R : z ∉ (slotT p q (k + 1)).image r := by
      intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      obtain ⟨e, he, hze⟩ := Finset.mem_biUnion.mp hz
      exact hFr e he i (hi ▸ (Finset.mem_filter.mp hze).2)
    refine layerBSet_congr_of_agree r z E E2 (tx p q) ?_ ?_ ?_
    · intro w
      exact hagree _ (not_mem_crossCut_of_mem_both (hsub1 (hsub0 hz_supp)) (hsub0 hz_supp) hz_not_R)
    · intro m hm i hi w
      have hri_supp : r i ∈ suppVertsF r F :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i))
      have hri_not_R : r i ∉ (slotT p q (k + 1)).image r := by
        intro hmem; obtain ⟨i', hi', heq⟩ := Finset.mem_image.mp hmem
        have := hr heq; subst this
        exact Finset.disjoint_left.mp (disjoint_slotB_slotT hm) hi hi'
      exact hagree _ (not_mem_crossCut_of_mem_both (hsub1 (hsub0 hri_supp)) (hsub0 hri_supp) hri_not_R)
    · intro m hm a ha w
      have ha_inB : a ∈ allUsedBF p q n r F E (tx p q + 1) :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨z, hz, Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), ha⟩⟩)
      have ha_not_R : a ∉ (slotT p q (k + 1)).image r := by
        intro hmem; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
        exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r z E m) ha
          (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
      exact hagree _ (not_mem_crossCut_of_mem_both (hsub1 (hsubB ha_inB)) (hsubB ha_inB) ha_not_R)
  have htrunks : ∀ e ∈ F, ∀ m ≤ k,
      trunkSetSym2 p q n r e E m = trunkSetSym2 p q n r e E2 m := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [trunkSetSym2_mk]
      have hx_mem : x ∈ endVertsF F :=
        Finset.mem_biUnion.mpr ⟨s(x, y), he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left x y⟩⟩
      have hy_mem : y ∈ endVertsF F :=
        Finset.mem_biUnion.mpr ⟨s(x, y), he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right x y⟩⟩
      refine trunkSet_congr_of_agree r x y E E2 (hlayers x hx_mem) (hlayers y hy_mem) ?_ ?_ k ?_ ?_
      · intro a ha u
        have ha_inB : a ∈ allUsedBF p q n r F E (tx p q + 1) :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨x, hx_mem, Finset.mem_biUnion.mpr ⟨tx p q, Finset.mem_range.mpr (by omega), ha⟩⟩)
        have ha_not_R : a ∉ (slotT p q (k + 1)).image r := by
          intro hmem; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
          exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r x E (tx p q)) ha
            (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
        exact hagree _ (not_mem_crossCut_of_mem_both (hsub1 (hsubB ha_inB)) (hsubB ha_inB) ha_not_R)
      · intro b hb u
        have hb_inB : b ∈ allUsedBF p q n r F E (tx p q + 1) :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨y, hy_mem, Finset.mem_biUnion.mpr ⟨tx p q, Finset.mem_range.mpr (by omega), hb⟩⟩)
        have hb_not_R : b ∉ (slotT p q (k + 1)).image r := by
          intro hmem; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
          exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r y E (tx p q)) hb
            (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
        exact hagree _ (not_mem_crossCut_of_mem_both (hsub1 (hsubB hb_inB)) (hsubB hb_inB) hb_not_R)
      · intro m hm i hi u
        have hri_supp : r i ∈ suppVertsF r F :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i))
        have hri_not_R : r i ∉ (slotT p q (k + 1)).image r := by
          intro hmem; obtain ⟨i', hi', heq⟩ := Finset.mem_image.mp hmem
          have := hr heq; subst this
          exact Finset.disjoint_left.mp (disjoint_slotT (by omega : m ≠ k + 1)) hi hi'
        exact hagree _ (not_mem_crossCut_of_mem_both (hsub1 (hsub0 hri_supp)) (hsub0 hri_supp) hri_not_R)
      · intro m hm a ha u
        have ha_in : a ∈ allUsedTF p q n r F E k := by
          cases k with
          | zero => omega
          | succ k' =>
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨s(x, y), he, Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm, ha⟩⟩)
        have ha_not_R : a ∉ (slotT p q (k + 1)).image r := by
          intro hmem; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
          exact Finset.disjoint_left.mp (trunkSet_disjoint_usedB2 r x y E m) ha
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i))))
        exact hagree _ (not_mem_crossCut_of_mem_both (hsub1 ha_in) ha_in ha_not_R)
  refine ⟨fun z hz m hm => (hlayers z hz m hm).symm, fun e he m hm => (htrunks e he m hm).symm, ?_⟩
  have hB_eq : allUsedBF p q n r F E2 (tx p q + 1) = allUsedBF p q n r F E (tx p q + 1) := by
    simp only [allUsedBF]; congr 1
    refine Finset.biUnion_congr rfl fun z hz => Finset.biUnion_congr rfl fun m hm => ?_
    exact (hlayers z hz m (by have := Finset.mem_range.mp hm; omega)).symm
  have hT_eq : ∀ t ≤ k + 1, allUsedTF p q n r F E2 t = allUsedTF p q n r F E t := by
    intro t ht
    cases t with
    | zero => exact hB_eq
    | succ t' =>
        simp only [allUsedTF]; rw [hB_eq]; congr 1
        refine Finset.biUnion_congr rfl fun e he => Finset.biUnion_congr rfl fun m hm => ?_
        exact (htrunks e he m (by have := Finset.mem_range.mp hm; omega)).symm
  show crossCut n (Finset.univ \ allUsedTF p q n r F E2 (k + 1))
      ((allUsedTF p q n r F E2 (k + 1) \ allUsedTF p q n r F E2 k) ∪ (slotT p q (k + 1)).image r) =
    crossCut n (Finset.univ \ allUsedTF p q n r F E (k + 1))
      ((allUsedTF p q n r F E (k + 1) \ allUsedTF p q n r F E k) ∪ (slotT p q (k + 1)).image r)
  rw [hT_eq (k + 1) le_rfl, hT_eq k (Nat.le_succ k)]

/-! ### Self-Consistency for the Final `IsoV` Cut (`cutIsoV`) -/

/-- `VsetH2 p q n` = first `⌊(1/4) * n^{p/q}⌋` vertices of `Fin n`. -/
noncomputable def mVH2 (p q n : ℕ) : ℕ :=
  Nat.floor ((1 : ℝ) / 4 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)))

noncomputable def VsetH2 (p q n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v.val < mVH2 p q n)

/-- Isolated vertices of `VsetH2` relative to `VsetH2 ∪ S`, where `S = allUsedTF p q n r F E (st p q)`. -/
noncomputable def isoVH2 (p q n : ℕ) (r : Fin (krH2 p q) → Fin n)
    (F : Finset (Sym2 (Fin n))) (E : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  let S := allUsedTF p q n r F E (st p q)
  (VsetH2 p q n \ S).filter fun v => ∀ u ∈ VsetH2 p q n ∪ S, s(v, u) ∉ E

/-- Final `IsoV` cut: edges between `isoVH2` and `Fin n \ (VsetH2 ∪ allUsedTF (st p q))`. -/
noncomputable def cutIsoV (p q n : ℕ) (r : Fin (krH2 p q) → Fin n)
    (F : Finset (Sym2 (Fin n))) (E : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  let S := allUsedTF p q n r F E (st p q)
  crossCut n (isoVH2 p q n r F E) (Finset.univ \ (VsetH2 p q n ∪ S))

lemma cutIsoV_selfConsistent {p q n : ℕ} (r : Fin (krH2 p q) → Fin n)
    (F : Finset (Sym2 (Fin n))) :
    ∀ E, ∀ E' ⊆ cutIsoV p q n r F E,
      (∀ z ∈ endVertsF F, ∀ m ≤ tx p q,
        layerBSet p q n r z ((E \ cutIsoV p q n r F E) ∪ E') m = layerBSet p q n r z E m) ∧
      (∀ e ∈ F, ∀ m ≤ st p q,
        trunkSetSym2 p q n r e ((E \ cutIsoV p q n r F E) ∪ E') m = trunkSetSym2 p q n r e E m) ∧
      isoVH2 p q n r F ((E \ cutIsoV p q n r F E) ∪ E') = isoVH2 p q n r F E ∧
      cutIsoV p q n r F ((E \ cutIsoV p q n r F E) ∪ E') = cutIsoV p q n r F E := by
  intro E E' hE'
  set S := allUsedTF p q n r F E (st p q)
  set U := cutIsoV p q n r F E
  set E2 := (E \ U) ∪ E'
  have hagree : ∀ e, e ∉ U → (e ∈ E ↔ e ∈ E2) := fun e he => by
    simp only [E2, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h => Or.inl ⟨h, he⟩, fun h => h.elim And.left (fun h' => absurd (hE' h') he)⟩
  have hnotU_S : ∀ v ∈ S, ∀ w, s(w, v) ∉ U := by
    intro v hv w hmem
    obtain ⟨a, ha, b, hb, heq⟩ := (Finset.mem_filter.mp hmem).2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ hv)
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).2 hv
  have hsubB : allUsedBF p q n r F E (tx p q + 1) ⊆ S :=
    allUsedTF_mono p q n r F E (Nat.zero_le _)
  have hsub0 : suppVertsF r F ⊆ S :=
    (allUsedBF_mono p q n r F E (Nat.zero_le _)).trans hsubB
  have hlayers : ∀ z ∈ endVertsF F, ∀ m ≤ tx p q,
      layerBSet p q n r z E m = layerBSet p q n r z E2 m := by
    intro z hz
    refine layerBSet_congr_of_agree r z E E2 (tx p q) ?_ ?_ ?_
    · intro w; exact hagree _ (hnotU_S z (hsub0 (Finset.mem_union_right _ hz)) w)
    · intro m _ i _ w
      exact hagree _ (hnotU_S (r i) (hsub0 (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))) w)
    · intro m hm a ha w
      have haB : a ∈ allUsedBF p q n r F E (tx p q + 1) :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨z, hz, Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), ha⟩⟩)
      exact hagree _ (hnotU_S a (hsubB haB) w)
  have htrunks : ∀ e ∈ F, ∀ m ≤ st p q,
      trunkSetSym2 p q n r e E m = trunkSetSym2 p q n r e E2 m := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [trunkSetSym2_mk]
      have hx : x ∈ endVertsF F :=
        Finset.mem_biUnion.mpr ⟨s(x, y), he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left x y⟩⟩
      have hy : y ∈ endVertsF F :=
        Finset.mem_biUnion.mpr ⟨s(x, y), he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right x y⟩⟩
      refine trunkSet_congr_of_agree r x y E E2 (hlayers x hx) (hlayers y hy) ?_ ?_ (st p q) ?_ ?_
      · intro a ha u
        have haB : a ∈ allUsedBF p q n r F E (tx p q + 1) :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨x, hx, Finset.mem_biUnion.mpr ⟨tx p q, Finset.mem_range.mpr (by omega), ha⟩⟩)
        exact hagree _ (hnotU_S a (hsubB haB) u)
      · intro b hb u
        have hbB : b ∈ allUsedBF p q n r F E (tx p q + 1) :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨y, hy, Finset.mem_biUnion.mpr ⟨tx p q, Finset.mem_range.mpr (by omega), hb⟩⟩)
        exact hagree _ (hnotU_S b (hsubB hbB) u)
      · intro m _ i _ u
        exact hagree _ (hnotU_S (r i) (hsub0 (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))) u)
      · intro m hm a ha u
        have haS : a ∈ S := by
          cases hst : st p q with
          | zero => omega
          | succ s' =>
              change a ∈ allUsedTF p q n r F E (st p q)
              rw [hst]
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨s(x, y), he, Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), ha⟩⟩)
        exact hagree _ (hnotU_S a haS u)
  have hS_eq : allUsedTF p q n r F E2 (st p q) = S := by
    have hB_eq : allUsedBF p q n r F E2 (tx p q + 1) = allUsedBF p q n r F E (tx p q + 1) := by
      simp only [allUsedBF]; congr 1
      refine Finset.biUnion_congr rfl fun z hz => Finset.biUnion_congr rfl fun m hm => ?_
      exact (hlayers z hz m (by have := Finset.mem_range.mp hm; omega)).symm
    change allUsedTF p q n r F E2 (st p q) = allUsedTF p q n r F E (st p q)
    cases hst : st p q with
    | zero => exact hB_eq
    | succ s' =>
        simp only [allUsedTF]; rw [hB_eq]; congr 1
        refine Finset.biUnion_congr rfl fun e he => Finset.biUnion_congr rfl fun m hm => ?_
        exact (htrunks e he m (by have := Finset.mem_range.mp hm; omega)).symm
  have hnotU_VS : ∀ v ∈ VsetH2 p q n ∪ S, ∀ u ∈ VsetH2 p q n ∪ S, s(v, u) ∉ U := by
    intro v hv u hu hmem
    obtain ⟨a, _, b, hb, heq⟩ := (Finset.mem_filter.mp hmem).2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact (Finset.mem_sdiff.mp hb).2 hu
    · exact (Finset.mem_sdiff.mp hb).2 hv
  have hiso_eq : isoVH2 p q n r F E2 = isoVH2 p q n r F E := by
    unfold isoVH2; dsimp only; rw [hS_eq]
    ext v; simp only [Finset.mem_filter, Finset.mem_sdiff]
    refine and_congr_right fun hv => forall₂_congr fun u hu => not_congr ?_
    exact (hagree _ (hnotU_VS v (Finset.mem_union_left _ hv.1) u hu)).symm
  refine ⟨fun z hz m hm => (hlayers z hz m hm).symm,
    fun e he m hm => (htrunks e he m hm).symm, hiso_eq, ?_⟩
  show crossCut n (isoVH2 p q n r F E2) (Finset.univ \ (VsetH2 p q n ∪ allUsedTF p q n r F E2 (st p q))) =
    crossCut n (isoVH2 p q n r F E) (Finset.univ \ (VsetH2 p q n ∪ allUsedTF p q n r F E (st p q)))
  rw [hS_eq, hiso_eq]

/-! ## Part 5: Elementary Real & Bernoulli Inequalities -/

lemma one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - (1 - x) ^ k ≤ (k : ℝ) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1 : 0 ≤ 1 - x := by linarith
      have h2 : (1 - x) ^ k ≤ 1 := pow_le_one₀ h1 (by linarith)
      nlinarith

lemma one_sub_pow_ge_half_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ)
    (hkx : (k : ℝ) * x ≤ 1 / 2) :
    (k : ℝ) * x / 2 ≤ 1 - (1 - x) ^ k := by
  have hu0 : 0 ≤ (k : ℝ) * x := by positivity
  have h1 : (1 - x) ^ k ≤ Real.exp (-((k : ℝ) * x)) := by
    have hstep : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    calc (1 - x) ^ k ≤ (Real.exp (-x)) ^ k := pow_le_pow_left₀ (by linarith) hstep k
      _ = Real.exp ((k : ℝ) * (-x)) := (Real.exp_nat_mul (-x) k).symm
      _ = Real.exp (-((k : ℝ) * x)) := by ring_nf
  have h2 : Real.exp (-((k : ℝ) * x)) ≤ 1 - (k : ℝ) * x / 2 := by
    have hexp_ge : 1 + (k : ℝ) * x ≤ Real.exp ((k : ℝ) * x) := by
      linarith [Real.add_one_le_exp ((k : ℝ) * x)]
    have hpos : 0 < 1 + (k : ℝ) * x := by linarith
    have hinv : Real.exp (-((k : ℝ) * x)) ≤ (1 + (k : ℝ) * x)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hpos hexp_ge
    have hrat : (1 + (k : ℝ) * x)⁻¹ ≤ 1 - (k : ℝ) * x / 2 := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith
    exact hinv.trans hrat
  linarith

/-- Specialization of `binomialRandom_real_chernoff_upper` at `t = Real.log 2`:
if `∑ q_i ≤ μ` and `a ≥ 4 * μ`, then `P(X ≥ a) ≤ exp(-a / 4)`. -/
lemma chernoff_upper_four_mu {ι : Type*} [DecidableEq ι]
    (n : ℕ) (pr : I) (s : Finset ι)
    (U : ι → Finset (Sym2 (Fin n)))
    (hU : ∀ i ∈ s, U i ⊆ allEdges n)
    (hdisj : (s : Set ι).PairwiseDisjoint U)
    (P : ι → Finset (Sym2 (Fin n)) → Prop) [∀ i, DecidablePred (P i)]
    (a μ : ℝ) (hμ : ∑ i ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) | P i (edgeFinset n G ∩ U i)} ≤ μ)
    (ha : 4 * μ ≤ a) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) | a ≤ ((s.filter (fun i => P i (edgeFinset n G ∩ U i))).card : ℝ)} ≤
      Real.exp (-a / 4) := by
  have ht : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc := binomialRandom_real_chernoff_upper n pr s U hU hdisj P (Real.log 2) a ht
  refine hc.trans (Real.exp_le_exp.mpr ?_)
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
      have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos ((1 : ℝ) / 2), Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos ((1 : ℝ) / 2)) h1
  have hμ0 : 0 ≤ μ := (Finset.sum_nonneg fun _ _ => measureReal_nonneg).trans hμ
  nlinarith

/-- Specialization of `binomialRandom_real_chernoff_lower` at `t = 1`:
if `μ ≤ ∑ q_i` and `a ≤ μ / 2`, then `P(X ≤ a) ≤ exp(-μ / 8)`. -/
lemma chernoff_lower_half_mu {ι : Type*} [DecidableEq ι]
    (n : ℕ) (pr : I) (s : Finset ι)
    (U : ι → Finset (Sym2 (Fin n)))
    (hU : ∀ i ∈ s, U i ⊆ allEdges n)
    (hdisj : (s : Set ι).PairwiseDisjoint U)
    (P : ι → Finset (Sym2 (Fin n)) → Prop) [∀ i, DecidablePred (P i)]
    (a μ : ℝ) (hμ : μ ≤ ∑ i ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) | P i (edgeFinset n G ∩ U i)})
    (hμ0 : 0 ≤ μ) (ha : a ≤ μ / 2) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) | ((s.filter (fun i => P i (edgeFinset n G ∩ U i))).card : ℝ) ≤ a} ≤
      Real.exp (-μ / 8) := by
  have hc := binomialRandom_real_chernoff_lower n pr s U hU hdisj P 1 a (by norm_num)
  refine hc.trans (Real.exp_le_exp.mpr ?_)
  have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 3 / 8 := by
    have h1 : (8 : ℝ) / 3 ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)
  have hneg : Real.exp (-1 : ℝ) - 1 ≤ -(5 : ℝ) / 8 := by linarith
  nlinarith

end ShelahSpencerZeroOneLaw.H2UnivSpec
