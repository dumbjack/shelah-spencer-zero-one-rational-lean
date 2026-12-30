module

public import Mathlib
public import Solution.Counter

/-!
# First-Order Definability Combinators and Deterministic Power-Set Tower

Provides a compositional first-order definability layer (`DefPred`) over
`FirstOrder.Language.graph`, together with the deterministic combinatorial machinery
for the Shelah–Spencer power-set tower (`tower`, `BIGGER`, threshold linear order `N*`,
first-order power-set bijection `EmptyCoded ∧ AddClosed ∧ Extensional`, and tower height
pinning `T - 1 ≤ |D_a| - 1 ≤ T`).

This module is purely deterministic (no probability) and is shared by both `H1` (`α = 1/q`)
and `H2` (`α = p/q`).
-/

@[expose] public section

open FirstOrder Finset
open scoped Classical

namespace ShelahSpencerZeroOneLaw.LogicTower

/-! ## Part 1: First-Order Definability Combinators (`DefPred`) -/

/-- A first-order definable `l`-ary predicate on finite simple graphs `SimpleGraph (Fin n)`. -/
structure DefPred (l : ℕ) where
  pred : ∀ (n : ℕ), SimpleGraph (Fin n) → (Fin l → Fin n) → Prop
  exists_bf : ∃ φ : Language.graph.Formula (Fin l),
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (xs : Fin l → Fin n),
      @Language.Formula.Realize Language.graph (Fin n) G.structure (Fin l) φ xs ↔ pred n G xs

namespace DefPred

/-- Lift a `Formula (Fin l)` into `DefPred l`. -/
def ofFormula {l : ℕ} (φ : Language.graph.Formula (Fin l)) : DefPred l where
  pred n G xs := @Language.Formula.Realize Language.graph (Fin n) G.structure (Fin l) φ xs
  exists_bf := ⟨φ, fun _ _ _ => Iff.rfl⟩

/-- Convert a `DefPred l` back into a `Formula (Fin l)` with exact realization equivalence. -/
noncomputable def toFormula {l : ℕ} (p : DefPred l) : Language.graph.Formula (Fin l) :=
  Classical.choose p.exists_bf

lemma realize_toFormula {l : ℕ} (p : DefPred l)
    (n : ℕ) (G : SimpleGraph (Fin n)) (xs : Fin l → Fin n) :
    @Language.Formula.Realize Language.graph (Fin n) G.structure (Fin l) p.toFormula xs ↔
      p.pred n G xs :=
  Classical.choose_spec p.exists_bf n G xs

/-- Variable reindexing. -/
def relabel {m l : ℕ} (f : Fin m → Fin l) (p : DefPred m) : DefPred l where
  pred n G xs := p.pred n G (xs ∘ f)
  exists_bf := by
    obtain ⟨φ, hφ⟩ := p.exists_bf
    refine ⟨φ.relabel f, fun n G xs => ?_⟩
    let _ : Language.graph.Structure (Fin n) := G.structure
    rw [Language.Formula.realize_relabel]
    exact hφ n G (xs ∘ f)

/-- Atomic equality `xs i = xs j`. -/
def eq {l : ℕ} (i j : Fin l) : DefPred l where
  pred _ _ xs := xs i = xs j
  exists_bf := by
    refine ⟨Language.Term.equal (Language.Term.var i) (Language.Term.var j), ?_⟩
    intro n G xs
    let _ : Language.graph.Structure (Fin n) := G.structure
    simp

/-- Atomic graph adjacency `G.Adj (xs i) (xs j)`. -/
def adj {l : ℕ} (i j : Fin l) : DefPred l where
  pred _ G xs := G.Adj (xs i) (xs j)
  exists_bf := by
    refine ⟨Language.BoundedFormula.rel (FirstOrder.Language.graphRel.adj)
      ![Language.Term.var (Sum.inl i), Language.Term.var (Sum.inl j)], ?_⟩
    intro n G xs
    let _ : Language.graph.Structure (Fin n) := G.structure
    simp only [Language.Formula.Realize]
    rfl

/-- Logical truth. -/
def top {l : ℕ} : DefPred l where
  pred _ _ _ := True
  exists_bf := ⟨⊤, fun _ _ _ => by simp⟩

/-- Logical negation. -/
def not {l : ℕ} (p : DefPred l) : DefPred l where
  pred n G xs := ¬ p.pred n G xs
  exists_bf := by
    obtain ⟨φ, hφ⟩ := p.exists_bf
    refine ⟨φ.not, fun n G xs => ?_⟩
    let _ : Language.graph.Structure (Fin n) := G.structure
    simp [hφ n G xs]

/-- Logical conjunction. -/
def and {l : ℕ} (p q : DefPred l) : DefPred l where
  pred n G xs := p.pred n G xs ∧ q.pred n G xs
  exists_bf := by
    obtain ⟨φ, hφ⟩ := p.exists_bf
    obtain ⟨ψ, hψ⟩ := q.exists_bf
    refine ⟨φ ⊓ ψ, fun n G xs => ?_⟩
    let _ : Language.graph.Structure (Fin n) := G.structure
    simp [hφ n G xs, hψ n G xs]

/-- Logical disjunction. -/
def or {l : ℕ} (p q : DefPred l) : DefPred l where
  pred n G xs := p.pred n G xs ∨ q.pred n G xs
  exists_bf := by
    obtain ⟨φ, hφ⟩ := p.exists_bf
    obtain ⟨ψ, hψ⟩ := q.exists_bf
    refine ⟨φ ⊔ ψ, fun n G xs => ?_⟩
    let _ : Language.graph.Structure (Fin n) := G.structure
    simp [hφ n G xs, hψ n G xs]

/-- Logical implication. -/
def imp {l : ℕ} (p q : DefPred l) : DefPred l where
  pred n G xs := p.pred n G xs → q.pred n G xs
  exists_bf := by
    obtain ⟨φ, hφ⟩ := p.exists_bf
    obtain ⟨ψ, hψ⟩ := q.exists_bf
    refine ⟨φ.imp ψ, fun n G xs => ?_⟩
    let _ : Language.graph.Structure (Fin n) := G.structure
    simp [hφ n G xs, hψ n G xs]

/-- Logical bi-implication. -/
def iff {l : ℕ} (p q : DefPred l) : DefPred l where
  pred n G xs := p.pred n G xs ↔ q.pred n G xs
  exists_bf := by
    obtain ⟨φ, hφ⟩ := (p.imp q).and (q.imp p) |>.exists_bf
    exact ⟨φ, fun n G xs => (hφ n G xs).trans iff_iff_implies_and_implies.symm⟩

private lemma snoc_eq_elim_lastCases {α : Type*} {l : ℕ} (xs : Fin l → α) (x : α) :
    (Sum.elim xs ![x] ∘ Fin.lastCases (Sum.inr (0 : Fin 1)) (fun i : Fin l => Sum.inl i)) =
      Fin.snoc xs x := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.snoc_last]
  · intro j
    simp [Fin.snoc_castSucc]

/-- Universal quantifier over the last variable. -/
def all {l : ℕ} (p : DefPred (l + 1)) : DefPred l where
  pred n G xs := ∀ x : Fin n, p.pred n G (Fin.snoc xs x)
  exists_bf := by
    obtain ⟨φ, hφ⟩ := p.exists_bf
    let ψ : Language.graph.BoundedFormula (Fin l) 1 :=
      Language.BoundedFormula.relabel
        (Fin.lastCases (Sum.inr (0 : Fin 1)) (fun i : Fin l => Sum.inl i)) φ
    refine ⟨ψ.all, fun n G xs => ?_⟩
    let _ : Language.graph.Structure (Fin n) := G.structure
    dsimp only [Language.Formula.Realize]
    rw [Language.BoundedFormula.realize_all]
    constructor <;> intro h x
    · have hx := h x
      dsimp only [ψ] at hx
      rw [Language.BoundedFormula.realize_relabel] at hx
      have h0 : (Fin.snoc (default : Fin 0 → Fin n) x) ∘ Fin.natAdd 1 = (default : Fin 0 → Fin n) :=
        Subsingleton.elim _ _
      have h1 : (Fin.snoc (default : Fin 0 → Fin n) x) ∘ Fin.castAdd 0 = ![x] := by
        funext i; fin_cases i; rfl
      rw [h0, h1, snoc_eq_elim_lastCases] at hx
      exact (hφ n G (Fin.snoc xs x)).mp hx
    · dsimp only [ψ]
      rw [Language.BoundedFormula.realize_relabel]
      have h0 : (Fin.snoc (default : Fin 0 → Fin n) x) ∘ Fin.natAdd 1 = (default : Fin 0 → Fin n) :=
        Subsingleton.elim _ _
      have h1 : (Fin.snoc (default : Fin 0 → Fin n) x) ∘ Fin.castAdd 0 = ![x] := by
        funext i; fin_cases i; rfl
      rw [h0, h1, snoc_eq_elim_lastCases]
      exact (hφ n G (Fin.snoc xs x)).mpr (h x)

/-- Existential quantifier over the last variable. -/
def ex {l : ℕ} (p : DefPred (l + 1)) : DefPred l where
  pred n G xs := ∃ x : Fin n, p.pred n G (Fin.snoc xs x)
  exists_bf := by
    obtain ⟨φ, hφ⟩ := p.not.all.not.exists_bf
    refine ⟨φ, fun n G xs => ?_⟩
    rw [hφ n G xs]
    dsimp only [not, all]
    push Not
    rfl

/-- Universal quantifier over `m` new variables (appended via `Fin.append`). -/
def allMany {l : ℕ} : ∀ (m : ℕ), DefPred (l + m) → DefPred l
  | 0, p => p
  | m + 1, p => allMany m p.all

/-- Finite conjunction over `Fin m`. -/
def finAnd {l m : ℕ} (f : Fin m → DefPred l) : DefPred l where
  pred n G xs := ∀ i : Fin m, (f i).pred n G xs
  exists_bf := by
    induction m with
    | zero =>
      refine ⟨⊤, fun _ _ _ => by simp⟩
    | succ m ih =>
      obtain ⟨φ, hφ⟩ := ih (fun i => f i.castSucc)
      obtain ⟨ψ, hψ⟩ := (f (Fin.last m)).exists_bf
      refine ⟨φ ⊓ ψ, fun n G xs => ?_⟩
      let _ : Language.graph.Structure (Fin n) := G.structure
      simp [hφ n G xs, hψ n G xs]
      exact ⟨fun ⟨h1, h2⟩ i => Fin.lastCases h2 h1 i,
        fun h => ⟨fun i => h i.castSucc, h (Fin.last m)⟩⟩

end DefPred

/-! ## Part 2: Power-Set Tower Arithmetic (`tower`) -/

/-- The exponential tower of twos: `tower 0 = 1`, `tower (k + 1) = 2 ^ tower k`. -/
def tower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ tower k

lemma tower_pos : ∀ k : ℕ, 0 < tower k
  | 0 => by simp [tower]
  | k + 1 => by simp [tower]

lemma tower_lt_succ (k : ℕ) : tower k < tower (k + 1) := by
  simp only [tower]
  exact Nat.lt_two_pow_self

lemma tower_strictMono : StrictMono tower :=
  strictMono_nat_of_lt_succ tower_lt_succ

lemma sum_tower_le (t : ℕ) : (∑ i ∈ Finset.range t, tower i) ≤ 2 * tower t := by
  induction t with
  | zero => simp [tower]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have h1 : 3 * tower t ≤ 2 * tower (t + 1) := by
      simp only [tower]
      cases ht : tower t with
      | zero => exact absurd ht (Nat.ne_of_gt (tower_pos t))
      | succ m =>
        have : 2 * (m + 1) ≤ 2 ^ (m + 1) := by
          clear ht ih
          induction m with
          | zero => norm_num
          | succ m ihm =>
            rw [pow_succ']
            omega
        omega
    omega

/-! ## Part 3: Deterministic Soundness & Completeness of `BIGGER`, `N*`, and `Bij` -/

/-- Soundness of `BIGGER`: if `S` gives a non-surjective injection from `A \ B` into `B \ A`,
then `A.card < B.card`. -/
lemma card_lt_of_bigger {α : Type*} [DecidableEq α] (A B : Finset α) (S : α → α → Prop)
    (hfun : ∀ x ∈ A \ B, ∃ y ∈ B \ A, S x y ∧ ∀ y' ∈ B \ A, S x y' → y' = y)
    (hinj : ∀ y ∈ B \ A, ∀ x₁ ∈ A \ B, ∀ x₂ ∈ A \ B, S x₁ y → S x₂ y → x₁ = x₂)
    (hnsurj : ∃ y₀ ∈ B \ A, ∀ x ∈ A \ B, ¬ S x y₀) :
    A.card < B.card := by
  classical
  obtain ⟨y₀, hy₀, hny₀⟩ := hnsurj
  let f : {x // x ∈ A \ B} → {y // y ∈ (B \ A).erase y₀} := fun ⟨x, hx⟩ =>
    let y := Classical.choose (hfun x hx)
    have hy := Classical.choose_spec (hfun x hx)
    ⟨y, Finset.mem_erase.mpr ⟨fun heq => hny₀ x hx (heq ▸ hy.2.1), hy.1⟩⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
    have hval : Classical.choose (hfun x₁ hx₁) = Classical.choose (hfun x₂ hx₂) :=
      congrArg Subtype.val heq
    have h1 := Classical.choose_spec (hfun x₁ hx₁)
    have h2 := Classical.choose_spec (hfun x₂ hx₂)
    have hx : x₁ = x₂ := hinj _ h1.1 x₁ hx₁ x₂ hx₂ h1.2.1 (hval ▸ h2.2.1)
    exact Subtype.ext hx
  have hcard_le : (A \ B).card ≤ ((B \ A).erase y₀).card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
  have hlt_diff : (A \ B).card < (B \ A).card := by
    rw [Finset.card_erase_of_mem hy₀] at hcard_le
    have hpos : 0 < (B \ A).card := Finset.card_pos.mpr ⟨y₀, hy₀⟩
    omega
  have hA : A.card = (A \ B).card + (A ∩ B).card := (Finset.card_sdiff_add_card_inter A B).symm
  have hB : B.card = (B \ A).card + (B ∩ A).card := (Finset.card_sdiff_add_card_inter B A).symm
  rw [Finset.inter_comm] at hB
  omega

/-- Completeness of `BIGGER`: if `A.card < B.card`, there exists a symmetric irreflexive
bipartite relation `H` on `A ∪ B` witnessing `BIGGER(A, B)`. -/
lemma exists_symm_bigger_rel {α : Type*} [DecidableEq α] (A B : Finset α)
    (hlt : A.card < B.card) :
    ∃ H : α → α → Prop,
      (∀ x y, H x y → H y x) ∧
      (∀ x, ¬ H x x) ∧
      (∀ x ∈ A \ B, ∃ y ∈ B \ A, H x y ∧ ∀ y' ∈ B \ A, H x y' → y' = y) ∧
      (∀ y ∈ B \ A, ∀ x₁ ∈ A \ B, ∀ x₂ ∈ A \ B, H x₁ y → H x₂ y → x₁ = x₂) ∧
      (∃ y₀ ∈ B \ A, ∀ x ∈ A \ B, ¬ H x y₀) := by
  classical
  have hA : A.card = (A \ B).card + (A ∩ B).card := (Finset.card_sdiff_add_card_inter A B).symm
  have hB : B.card = (B \ A).card + (B ∩ A).card := (Finset.card_sdiff_add_card_inter B A).symm
  rw [Finset.inter_comm] at hB
  have hlt_diff : (A \ B).card < (B \ A).card := by omega
  let eA := (A \ B).equivFin
  let eB := (B \ A).equivFin
  let g : {x // x ∈ A \ B} → {y // y ∈ B \ A} := fun x =>
    eB.symm ⟨(eA x).val, lt_trans (eA x).isLt hlt_diff⟩
  have hg_inj : Function.Injective g := by
    intro x₁ x₂ h
    have h1 := congrArg (fun z => (eB z).val) h
    simp only [g, Equiv.apply_symm_apply] at h1
    exact eA.injective (Fin.ext h1)
  let H : α → α → Prop := fun u v =>
    (∃ (hu : u ∈ A \ B), v = (g ⟨u, hu⟩).val) ∨
    (∃ (hv : v ∈ A \ B), u = (g ⟨v, hv⟩).val)
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h; rcases h with h | h; exact Or.inr h; exact Or.inl h
  · intro x hx
    rcases hx with ⟨hmem, heq⟩ | ⟨hmem, heq⟩
    · have h2 : x ∈ B \ A := heq ▸ (g ⟨x, hmem⟩).property
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_sdiff.mp h2).1
    · have h2 : x ∈ B \ A := heq ▸ (g ⟨x, hmem⟩).property
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_sdiff.mp h2).1
  · intro x hx
    refine ⟨(g ⟨x, hx⟩).val, (g ⟨x, hx⟩).property, Or.inl ⟨hx, rfl⟩, ?_⟩
    intro y' hy' hH
    rcases hH with ⟨_, rfl⟩ | ⟨hy'A, _⟩
    · rfl
    · exact absurd (Finset.mem_sdiff.mp hy'A).1 (Finset.mem_sdiff.mp hy').2
  · intro y hy x₁ hx₁ x₂ hx₂ h1 h2
    have h1' : y = (g ⟨x₁, hx₁⟩).val := by
      rcases h1 with ⟨_, h⟩ | ⟨hyA, _⟩
      · exact h
      · exact absurd (Finset.mem_sdiff.mp hyA).1 (Finset.mem_sdiff.mp hy).2
    have h2' : y = (g ⟨x₂, hx₂⟩).val := by
      rcases h2 with ⟨_, h⟩ | ⟨hyA, _⟩
      · exact h
      · exact absurd (Finset.mem_sdiff.mp hyA).1 (Finset.mem_sdiff.mp hy).2
    have hsub : g ⟨x₁, hx₁⟩ = g ⟨x₂, hx₂⟩ := Subtype.ext (h1'.symm.trans h2')
    exact congrArg Subtype.val (hg_inj hsub)
  · let y₀ := eB.symm ⟨(A \ B).card, hlt_diff⟩
    refine ⟨y₀.val, y₀.property, ?_⟩
    intro x hx hH
    rcases hH with ⟨_, heq⟩ | ⟨hy₀A, _⟩
    · have hsub : y₀ = g ⟨x, hx⟩ := Subtype.ext heq
      have hval := congrArg (fun z => (eB z).val) hsub
      simp only [y₀, g, Equiv.apply_symm_apply] at hval
      exact Nat.ne_of_gt (eA ⟨x, hx⟩).isLt hval
    · exact absurd (Finset.mem_sdiff.mp hy₀A).1 (Finset.mem_sdiff.mp y₀.property).2

/-- Threshold linear order `N*`: given any nonempty `D : Finset α`, there exist a symmetric
irreflexive relation `H` on `D` and a subset `U ⊆ D` such that the strict-subset relation on
`N*(x) = {z ∈ D | (x ∈ U ∧ z = x) ∨ (z ≠ x ∧ H x z)}` is a strict linear order on `D`. -/
lemma exists_threshold_linord {α : Type*} [DecidableEq α] (D : Finset α) :
    ∃ (H : α → α → Prop) (U : Finset α),
      (∀ x y, H x y → H y x) ∧
      (∀ x, ¬ H x x) ∧
      U ⊆ D ∧
      let inNStar (x z : α) : Prop := (x ∈ U ∧ z = x) ∨ (z ≠ x ∧ H x z)
      let lt (x y : α) : Prop :=
        (∀ z ∈ D, inNStar x z → inNStar y z) ∧
        (∃ z ∈ D, inNStar y z ∧ ¬ inNStar x z)
      (∀ x ∈ D, ¬ lt x x) ∧
      (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, lt x y → lt y z → lt x z) ∧
      (∀ x ∈ D, ∀ y ∈ D, lt x y ∨ x = y ∨ lt y x) := by
  classical
  let t := D.card
  let e := D.equivFin
  let H : α → α → Prop := fun x y =>
    ∃ (hx : x ∈ D) (hy : y ∈ D), x ≠ y ∧ (e ⟨x, hx⟩).val + (e ⟨y, hy⟩).val ≥ t
  let U : Finset α := D.filter (fun x => ∃ (hx : x ∈ D), 2 * (e ⟨x, hx⟩).val ≥ t)
  refine ⟨H, U, ?_, ?_, Finset.filter_subset _ _, ?_⟩
  · intro x y ⟨hx, hy, hne, hsum⟩
    exact ⟨hy, hx, hne.symm, by omega⟩
  · intro x ⟨_, _, hne, _⟩
    exact hne rfl
  · dsimp only
    have hNStar_iff : ∀ (x : α) (hx : x ∈ D) (z : α) (hz : z ∈ D),
        ((x ∈ U ∧ z = x) ∨ (z ≠ x ∧ H x z)) ↔ (e ⟨x, hx⟩).val + (e ⟨z, hz⟩).val ≥ t := by
      intro x hx z hz
      constructor
      · rintro (⟨hxU, rfl⟩ | ⟨hne, ⟨_, _, _, hsum⟩⟩)
        · obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hxU
          omega
        · exact hsum
      · intro hsum
        by_cases hzx : z = x
        · subst hzx
          refine Or.inl ⟨Finset.mem_filter.mpr ⟨hx, hx, by omega⟩, rfl⟩
        · exact Or.inr ⟨hzx, hx, hz, Ne.symm hzx, hsum⟩
    have hlt_iff : ∀ (x : α) (hx : x ∈ D) (y : α) (hy : y ∈ D),
        ((∀ z ∈ D, ((x ∈ U ∧ z = x) ∨ (z ≠ x ∧ H x z)) → ((y ∈ U ∧ z = y) ∨ (z ≠ y ∧ H y z))) ∧
         (∃ z ∈ D, ((y ∈ U ∧ z = y) ∨ (z ≠ y ∧ H y z)) ∧ ¬ ((x ∈ U ∧ z = x) ∨ (z ≠ x ∧ H x z)))) ↔
        (e ⟨x, hx⟩).val < (e ⟨y, hy⟩).val := by
      intro x hx y hy
      constructor
      · rintro ⟨_, z, hz, hyz, hnxz⟩
        rw [hNStar_iff y hy z hz] at hyz
        rw [hNStar_iff x hx z hz] at hnxz
        omega
      · intro hlt
        refine ⟨?_, ?_⟩
        · intro z hz hxz
          rw [hNStar_iff x hx z hz] at hxz
          rw [hNStar_iff y hy z hz]
          omega
        · have hidx : t - (e ⟨y, hy⟩).val < t := by
            have := (e ⟨y, hy⟩).isLt
            omega
          let z := e.symm ⟨t - (e ⟨y, hy⟩).val, hidx⟩
          refine ⟨z.val, z.property, ?_, ?_⟩
          · rw [hNStar_iff y hy z.val z.property]
            rw [show (⟨z.val, z.property⟩ : {x // x ∈ D}) = z from Subtype.eta z _]
            simp only [z, Equiv.apply_symm_apply]
            have := (e ⟨y, hy⟩).isLt
            omega
          · rw [hNStar_iff x hx z.val z.property]
            rw [show (⟨z.val, z.property⟩ : {x // x ∈ D}) = z from Subtype.eta z _]
            simp only [z, Equiv.apply_symm_apply]
            have := (e ⟨y, hy⟩).isLt
            omega
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hxx
      exact lt_irrefl _ ((hlt_iff x hx x hx).mp hxx)
    · intro x hx y hy z hz hxy hyz
      exact (hlt_iff x hx z hz).mpr (lt_trans ((hlt_iff x hx y hy).mp hxy) ((hlt_iff y hy z hz).mp hyz))
    · intro x hx y hy
      rcases lt_trichotomy (e ⟨x, hx⟩).val (e ⟨y, hy⟩).val with h | h | h
      · exact Or.inl ((hlt_iff x hx y hy).mpr h)
      · exact Or.inr (Or.inl (congrArg Subtype.val (e.injective (Fin.ext h))))
      · exact Or.inr (Or.inr ((hlt_iff y hy x hx).mpr h))

/-- First-order power-set bijection soundness: if `B` codes `∅ ⊆ A`, is closed under adding
any `x ∈ A`, and is extensional on `A`, then `B.card = 2 ^ A.card`. -/
lemma card_eq_two_pow_of_powerset_bij {α : Type*} [DecidableEq α]
    (A B : Finset α) (M : α → α → Prop)
    (hempty : ∃ b₀ ∈ B, ∀ x ∈ A, ¬ M b₀ x)
    (hadd : ∀ b ∈ B, ∀ x ∈ A, ∃ b' ∈ B, ∀ y ∈ A, M b' y ↔ (M b y ∨ y = x))
    (hext : ∀ b₁ ∈ B, ∀ b₂ ∈ B, (∀ x ∈ A, M b₁ x ↔ M b₂ x) → b₁ = b₂) :
    B.card = 2 ^ A.card := by
  classical
  let φ : {b // b ∈ B} → {S // S ∈ A.powerset} := fun ⟨b, _⟩ =>
    ⟨A.filter (fun x => M b x), Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ h
    have hset : A.filter (fun x => M b₁ x) = A.filter (fun x => M b₂ x) := congrArg Subtype.val h
    refine Subtype.ext (hext b₁ hb₁ b₂ hb₂ ?_)
    intro x hx
    have := Finset.ext_iff.mp hset x
    simpa [hx] using this
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨S, hS⟩
    have hSA : S ⊆ A := Finset.mem_powerset.mp hS
    suffices ∃ b ∈ B, A.filter (fun x => M b x) = S by
      obtain ⟨b, hb, hEq⟩ := this
      exact ⟨⟨b, hb⟩, Subtype.ext hEq⟩
    clear hS
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨b₀, hb₀, h0⟩ := hempty
      refine ⟨b₀, hb₀, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hx => h0 x hx
    | @insert x T hxT ih =>
      have hxA : x ∈ A := hSA (Finset.mem_insert_self x T)
      have hTA : T ⊆ A := (Finset.subset_insert x T).trans hSA
      obtain ⟨b, hb, hbT⟩ := ih hTA
      obtain ⟨b', hb', hb'spec⟩ := hadd b hb x hxA
      refine ⟨b', hb', ?_⟩
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hyA, hyM⟩
        rcases (hb'spec y hyA).mp hyM with hby | rfl
        · right
          rw [← hbT]
          exact Finset.mem_filter.mpr ⟨hyA, hby⟩
        · left; rfl
      · rintro (rfl | hyT)
        · exact ⟨hxA, (hb'spec y hxA).mpr (Or.inr rfl)⟩
        · have hyA : y ∈ A := hTA hyT
          rw [← hbT] at hyT
          exact ⟨hyA, (hb'spec y hyA).mpr (Or.inl (Finset.mem_filter.mp hyT).2)⟩
  have hbij := Fintype.card_of_bijective ⟨hφ_inj, hφ_surj⟩
  simpa [Fintype.card_coe, Finset.card_powerset] using hbij

/-! ## Part 4: Extra `DefPred` Combinators (`ofEquiv`, `exMany`) and Partition Lemma -/

namespace DefPred

/-- Replace `pred` with a provably equivalent predicate (keeps formulas readable). -/
def ofEquiv {l : ℕ} (p : DefPred l)
    (P : ∀ (n : ℕ), SimpleGraph (Fin n) → (Fin l → Fin n) → Prop)
    (h : ∀ n G xs, p.pred n G xs ↔ P n G xs) : DefPred l where
  pred := P
  exists_bf := by
    obtain ⟨φ, hφ⟩ := p.exists_bf
    exact ⟨φ, fun n G xs => (hφ n G xs).trans (h n G xs)⟩

@[simp] lemma ofEquiv_pred {l : ℕ} (p : DefPred l)
    (P : ∀ (n : ℕ), SimpleGraph (Fin n) → (Fin l → Fin n) → Prop)
    (h : ∀ n G xs, p.pred n G xs ↔ P n G xs)
    (n : ℕ) (G : SimpleGraph (Fin n)) (xs : Fin l → Fin n) :
    (p.ofEquiv P h).pred n G xs = P n G xs := rfl

/-- Cast-free vector concatenation `Fin l → α` and `Fin m → α` into `Fin (l + m) → α`. -/
def appendVec {α : Type*} {l m : ℕ} (xs : Fin l → α) (ys : Fin m → α) : Fin (l + m) → α :=
  fun i => if h : i.val < l then xs ⟨i.val, h⟩ else ys ⟨i.val - l, by omega⟩

lemma appendVec_castAdd {α : Type*} {l m : ℕ} (xs : Fin l → α) (ys : Fin m → α) (i : Fin l) :
    appendVec xs ys (Fin.castAdd m i) = xs i := by
  simp [appendVec, i.isLt]

lemma appendVec_natAdd {α : Type*} {l m : ℕ} (xs : Fin l → α) (ys : Fin m → α) (j : Fin m) :
    appendVec xs ys (Fin.natAdd l j) = ys j := by
  have h : ¬ (l + j.val < l) := by omega
  simp [appendVec, h]

/-- Existential quantifier over `m` new variables (appended via `appendVec`). -/
def exMany {l : ℕ} : ∀ (m : ℕ), DefPred (l + m) → DefPred l
  | 0, p => p
  | m + 1, p => exMany m p.ex

lemma exMany_pred {l : ℕ} : ∀ (m : ℕ) (p : DefPred (l + m)) (n : ℕ)
    (G : SimpleGraph (Fin n)) (xs : Fin l → Fin n),
    (exMany m p).pred n G xs ↔ ∃ ys : Fin m → Fin n, p.pred n G (appendVec xs ys)
  | 0, p, n, G, xs => by
    simp only [exMany]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      convert h using 1
      funext i
      simp [appendVec]
    · rintro ⟨ys, h⟩
      convert h using 1
      funext i
      simp [appendVec]
  | m + 1, p, n, G, xs => by
    simp only [exMany]
    rw [exMany_pred m p.ex n G xs]
    dsimp only [ex]
    constructor
    · rintro ⟨ys, y, hy⟩
      refine ⟨Fin.snoc ys y, ?_⟩
      convert hy using 1
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last, appendVec, Fin.val_last]
        have h1 : ¬ (l.add m < l) := by simp [Nat.add_eq]
        simp only [h1, ↓reduceDIte]
        have hsub : (⟨l.add m - l, by simp [Nat.add_eq]⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext (by simp [Nat.add_eq])
        rw [hsub, Fin.snoc_last]
      · intro j
        simp only [Fin.snoc_castSucc, appendVec, Fin.val_castSucc]
        by_cases hj : j.val < l
        · simp [hj]
        · simp only [hj, ↓reduceDIte]
          have hsub : (⟨j.val - l, by omega⟩ : Fin (m + 1)) = (⟨j.val - l, by omega⟩ : Fin m).castSucc := rfl
          rw [hsub, Fin.snoc_castSucc]
    · rintro ⟨ys, hy⟩
      refine ⟨Fin.init ys, ys (Fin.last m), ?_⟩
      convert hy using 1
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last, appendVec, Fin.val_last]
        have h1 : ¬ (l.add m < l) := by simp [Nat.add_eq]
        simp only [h1, ↓reduceDIte]
        have hsub : (⟨l.add m - l, by simp [Nat.add_eq]⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext (by simp [Nat.add_eq])
        rw [hsub]
      · intro j
        simp only [Fin.snoc_castSucc, appendVec, Fin.val_castSucc]
        by_cases hj : j.val < l
        · simp [hj]
        · simp only [hj, ↓reduceDIte, Fin.init]
          rfl

end DefPred

/-- Any finite set `A` with `|A| ≥ t + ∑_{i < t} tower i` contains a subset `D` of size `t`
and `t` pairwise disjoint subsets `L 0, ..., L (t-1) ⊆ A \ D` with `|L i| = tower i`. -/
lemma exists_disjoint_tower_partition {α : Type*} [DecidableEq α] (A : Finset α) (t : ℕ)
    (hcard : t + ∑ i ∈ Finset.range t, tower i ≤ A.card) :
    ∃ (D : Finset α) (L : Fin t → Finset α),
      D ⊆ A ∧ D.card = t ∧
      (∀ i, L i ⊆ A \ D) ∧
      (∀ i, (L i).card = tower i.val) ∧
      (∀ i j, i ≠ j → Disjoint (L i) (L j)) := by
  classical
  have htA : t ≤ A.card := le_trans (Nat.le_add_right _ _) hcard
  obtain ⟨D, hDA, hDcard⟩ := Finset.exists_subset_card_eq htA
  have hMcard : ∑ i ∈ Finset.range t, tower i ≤ (A \ D).card := by
    rw [Finset.card_sdiff_of_subset hDA, hDcard]
    omega
  suffices ∀ (m : ℕ) (B : Finset α), ∑ i ∈ Finset.range m, tower i ≤ B.card →
      ∃ L : Fin m → Finset α,
        (∀ i, L i ⊆ B) ∧ (∀ i, (L i).card = tower i.val) ∧
        (∀ i j, i ≠ j → Disjoint (L i) (L j)) by
    obtain ⟨L, hLB, hLcard, hLdisj⟩ := this t (A \ D) hMcard
    exact ⟨D, L, hDA, hDcard, hLB, hLcard, hLdisj⟩
  intro m
  induction m with
  | zero =>
    intro B _
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    intro B hB
    rw [Finset.sum_range_succ] at hB
    have htm : tower m ≤ B.card := le_trans (Nat.le_add_left _ _) hB
    obtain ⟨Lm, hLmB, hLmcard⟩ := Finset.exists_subset_card_eq htm
    have hB' : ∑ i ∈ Finset.range m, tower i ≤ (B \ Lm).card := by
      rw [Finset.card_sdiff_of_subset hLmB, hLmcard]
      omega
    obtain ⟨L, hLB', hLcard, hLdisj⟩ := ih (B \ Lm) hB'
    refine ⟨Fin.snoc L Lm, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hLmB
      · intro j
        simpa using (hLB' j).trans Finset.sdiff_subset
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hLmcard
      · intro j
        simpa using hLcard j
    · intro i j
      refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
      · intro hij; exact absurd rfl hij
      · intro j' _
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact Finset.disjoint_sdiff.mono_right (hLB' j')
      · intro i' _
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact (Finset.disjoint_sdiff.mono_right (hLB' i')).symm
      · intro i' j' hij
        simp only [Fin.snoc_castSucc]
        exact hLdisj j' i' (fun h => hij (by rw [h]))

/-- Existence of a power-set bijection relation `M : α → α → Prop` between disjoint sets `A, B`
when `B.card = 2 ^ A.card`. -/
lemma exists_powerset_bij_rel {α : Type*} [DecidableEq α] (A B : Finset α)
    (hcard : B.card = 2 ^ A.card) :
    ∃ M : α → α → Prop,
      (∃ b₀ ∈ B, ∀ x ∈ A, ¬ M b₀ x) ∧
      (∀ b ∈ B, ∀ x ∈ A, ∃ b' ∈ B, ∀ y ∈ A, M b' y ↔ (M b y ∨ y = x)) ∧
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, (∀ x ∈ A, M b₁ x ↔ M b₂ x) → b₁ = b₂) := by
  classical
  have hcard' : Fintype.card {b // b ∈ B} = Fintype.card {S // S ∈ A.powerset} := by
    simp [Fintype.card_coe, Finset.card_powerset, hcard]
  obtain ⟨e⟩ := Fintype.card_eq.mp hcard'
  let M : α → α → Prop := fun b x => ∃ hb : b ∈ B, x ∈ (e ⟨b, hb⟩).val
  refine ⟨M, ?_, ?_, ?_⟩
  · let b₀ := e.symm ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset A)⟩
    refine ⟨b₀.val, b₀.property, fun x _ hx => ?_⟩
    obtain ⟨hb₀, hxmem⟩ := hx
    rw [show (⟨b₀.val, hb₀⟩ : {b // b ∈ B}) = b₀ from Subtype.eta b₀ _] at hxmem
    simp [b₀] at hxmem
  · intro b hb x hx
    let S := (e ⟨b, hb⟩).val
    have hSA : S ⊆ A := Finset.mem_powerset.mp (e ⟨b, hb⟩).property
    have hS'A : insert x S ⊆ A := Finset.insert_subset_iff.mpr ⟨hx, hSA⟩
    let b' := e.symm ⟨insert x S, Finset.mem_powerset.mpr hS'A⟩
    refine ⟨b'.val, b'.property, fun y _ => ?_⟩
    constructor
    · rintro ⟨hb', hymem⟩
      rw [show (⟨b'.val, hb'⟩ : {b // b ∈ B}) = b' from Subtype.eta b' _] at hymem
      simp only [b', Equiv.apply_symm_apply, Finset.mem_insert] at hymem
      rcases hymem with rfl | hyS
      · exact Or.inr rfl
      · exact Or.inl ⟨hb, hyS⟩
    · rintro (⟨hb', hyS⟩ | rfl)
      · refine ⟨b'.property, ?_⟩
        rw [show (⟨b'.val, b'.property⟩ : {b // b ∈ B}) = b' from Subtype.eta b' _]
        simp only [b', Equiv.apply_symm_apply, Finset.mem_insert]
        exact Or.inr hyS
      · refine ⟨b'.property, ?_⟩
        rw [show (⟨b'.val, b'.property⟩ : {b // b ∈ B}) = b' from Subtype.eta b' _]
        simp [b']
  · intro b₁ hb₁ b₂ hb₂ hiff
    have hS : (e ⟨b₁, hb₁⟩).val = (e ⟨b₂, hb₂⟩).val := by
      ext x
      have h1A := Finset.mem_powerset.mp (e ⟨b₁, hb₁⟩).property
      have h2A := Finset.mem_powerset.mp (e ⟨b₂, hb₂⟩).property
      constructor
      · intro hx
        have hxA : x ∈ A := h1A hx
        have := (hiff x hxA).mp ⟨hb₁, hx⟩
        exact this.2
      · intro hx
        have hxA : x ∈ A := h2A hx
        have := (hiff x hxA).mpr ⟨hb₂, hx⟩
        exact this.2
    have hsub : (⟨b₁, hb₁⟩ : {b // b ∈ B}) = ⟨b₂, hb₂⟩ := e.injective (Subtype.ext hS)
    exact congrArg Subtype.val hsub

/-! ## Part 5: Abstract `UnivPairs`, First-Order Tower Formulas, and Main Pinning Theorem -/

/-- Pair-universality of a symmetric ternary relation `S r v x y` for every injective `r`
and every set `F` of at most `M` non-diagonal unordered pairs disjoint from `range r`. -/
def UnivPairs {n k_r : ℕ}
    (S : (Fin k_r → Fin n) → Fin n → Fin n → Fin n → Prop) (M : ℕ) : Prop :=
  ∀ (r : Fin k_r → Fin n), Function.Injective r →
    ∀ (F : Finset (Sym2 (Fin n))),
      F.card ≤ M →
      (∀ e ∈ F, ¬ e.IsDiag) →
      (∀ e ∈ F, ∀ i : Fin k_r, r i ∉ e) →
      ∀ (f : Sym2 (Fin n) → Bool),
        ∃ v : Fin n, ∀ x y : Fin n, s(x, y) ∈ F → (S r v x y ↔ f s(x, y) = true)

section TowerFormulas

variable {k_r k_x : ℕ}

abbrev kParam (k_r k_x : ℕ) : ℕ := k_r + k_x + 6

def rOf {α : Type*} (a : Fin (kParam k_r k_x) → α) : Fin k_r → α :=
  fun i => a ⟨i.val, by unfold kParam; omega⟩

def xOf {α : Type*} (a : Fin (kParam k_r k_x) → α) : Fin k_x → α :=
  fun i => a ⟨k_r + i.val, by unfold kParam; omega⟩

def x0Of {α : Type*} (a : Fin (kParam k_r k_x) → α) : α :=
  a ⟨k_r + k_x, by unfold kParam; omega⟩

def d0Of {α : Type*} (a : Fin (kParam k_r k_x) → α) : α :=
  a ⟨k_r + k_x + 1, by unfold kParam; omega⟩

def vOrdOf {α : Type*} (a : Fin (kParam k_r k_x) → α) : α :=
  a ⟨k_r + k_x + 2, by unfold kParam; omega⟩

def sOrdOf {α : Type*} (a : Fin (kParam k_r k_x) → α) : α :=
  a ⟨k_r + k_x + 3, by unfold kParam; omega⟩

def wTowOf {α : Type*} (a : Fin (kParam k_r k_x) → α) : α :=
  a ⟨k_r + k_x + 4, by unfold kParam; omega⟩

def wMemOf {α : Type*} (a : Fin (kParam k_r k_x) → α) : α :=
  a ⟨k_r + k_x + 5, by unfold kParam; omega⟩

/-- Pack `(r, X, x0, d0, vOrd, sOrd, wTow, wMem)` into `Fin (kParam k_r k_x) → α`. -/
def packParam {α : Type*} (r : Fin k_r → α) (X : Fin k_x → α)
    (x0 d0 vOrd sOrd wTow wMem : α) : Fin (kParam k_r k_x) → α :=
  fun idx =>
    if h1 : idx.val < k_r then r ⟨idx.val, h1⟩
    else if h2 : idx.val < k_r + k_x then X ⟨idx.val - k_r, by omega⟩
    else if idx.val = k_r + k_x then x0
    else if idx.val = k_r + k_x + 1 then d0
    else if idx.val = k_r + k_x + 2 then vOrd
    else if idx.val = k_r + k_x + 3 then sOrd
    else if idx.val = k_r + k_x + 4 then wTow
    else wMem

lemma rOf_packParam {α : Type*} (r : Fin k_r → α) (X : Fin k_x → α)
    (x0 d0 vOrd sOrd wTow wMem : α) :
    rOf (packParam r X x0 d0 vOrd sOrd wTow wMem) = r := by
  funext i; simp [rOf, packParam, i.isLt]

lemma xOf_packParam {α : Type*} (r : Fin k_r → α) (X : Fin k_x → α)
    (x0 d0 vOrd sOrd wTow wMem : α) :
    xOf (packParam r X x0 d0 vOrd sOrd wTow wMem) = X := by
  funext i
  have h1 : ¬ (k_r + i.val < k_r) := by omega
  have h2 : k_r + i.val < k_r + k_x := by omega
  simp [xOf, packParam, h1, h2]

lemma x0Of_packParam {α : Type*} (r : Fin k_r → α) (X : Fin k_x → α)
    (x0 d0 vOrd sOrd wTow wMem : α) :
    x0Of (packParam r X x0 d0 vOrd sOrd wTow wMem) = x0 := by
  have h1 : ¬ (k_r + k_x < k_r) := by omega
  simp [x0Of, packParam, h1]

lemma d0Of_packParam {α : Type*} (r : Fin k_r → α) (X : Fin k_x → α)
    (x0 d0 vOrd sOrd wTow wMem : α) :
    d0Of (packParam r X x0 d0 vOrd sOrd wTow wMem) = d0 := by
  have h1 : ¬ (k_r + k_x + 1 < k_r) := by omega
  have h2 : ¬ (k_r + k_x + 1 < k_r + k_x) := by omega
  simp [d0Of, packParam, h1, h2]

lemma vOrdOf_packParam {α : Type*} (r : Fin k_r → α) (X : Fin k_x → α)
    (x0 d0 vOrd sOrd wTow wMem : α) :
    vOrdOf (packParam r X x0 d0 vOrd sOrd wTow wMem) = vOrd := by
  have h1 : ¬ (k_r + k_x + 2 < k_r) := by omega
  have h2 : ¬ (k_r + k_x + 2 < k_r + k_x) := by omega
  simp [vOrdOf, packParam, h1, h2]

lemma sOrdOf_packParam {α : Type*} (r : Fin k_r → α) (X : Fin k_x → α)
    (x0 d0 vOrd sOrd wTow wMem : α) :
    sOrdOf (packParam r X x0 d0 vOrd sOrd wTow wMem) = sOrd := by
  have h1 : ¬ (k_r + k_x + 3 < k_r) := by omega
  have h2 : ¬ (k_r + k_x + 3 < k_r + k_x) := by omega
  simp [sOrdOf, packParam, h1, h2]

lemma wTowOf_packParam {α : Type*} (r : Fin k_r → α) (X : Fin k_x → α)
    (x0 d0 vOrd sOrd wTow wMem : α) :
    wTowOf (packParam r X x0 d0 vOrd sOrd wTow wMem) = wTow := by
  have h1 : ¬ (k_r + k_x + 4 < k_r) := by omega
  have h2 : ¬ (k_r + k_x + 4 < k_r + k_x) := by omega
  simp [wTowOf, packParam, h1, h2]

lemma wMemOf_packParam {α : Type*} (r : Fin k_r → α) (X : Fin k_x → α)
    (x0 d0 vOrd sOrd wTow wMem : α) :
    wMemOf (packParam r X x0 d0 vOrd sOrd wTow wMem) = wMem := by
  have h1 : ¬ (k_r + k_x + 5 < k_r) := by omega
  have h2 : ¬ (k_r + k_x + 5 < k_r + k_x) := by omega
  simp [wMemOf, packParam, h1, h2]

/-- Helper to evaluate `rel_p` on `(r, v, x, y)`. -/
def evalRel (rel_p : DefPred (k_r + 3)) {n : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin k_r → Fin n) (v x y : Fin n) : Prop :=
  rel_p.pred n G (Fin.snoc (Fin.snoc (Fin.snoc r v) x) y)

/-- Helper to evaluate `nbhd_p` on `(X, z)`. -/
def evalNbhd (nbhd_p : DefPred (k_x + 1)) {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Fin k_x → Fin n) (z : Fin n) : Prop :=
  nbhd_p.pred n G (Fin.snoc X z)

/-- Helper to build a `DefPred l` evaluating `rel_p` at variable indices `(ir, iv, ix, iy)`. -/
def mkRelPred {l : ℕ} (rel_p : DefPred (k_r + 3))
    (ir : Fin k_r → Fin l) (iv ix iy : Fin l) : DefPred l :=
  (rel_p.relabel (Fin.snoc (Fin.snoc (Fin.snoc ir iv) ix) iy)).ofEquiv
    (fun n G xs => evalRel rel_p G (xs ∘ ir) (xs iv) (xs ix) (xs iy))
    (by
      intro n G xs
      dsimp only [DefPred.relabel, evalRel]
      have hcomp : xs ∘ Fin.snoc (Fin.snoc (Fin.snoc ir iv) ix) iy =
          Fin.snoc (Fin.snoc (Fin.snoc (xs ∘ ir) (xs iv)) (xs ix)) (xs iy) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j
          simp only [Function.comp_apply, Fin.snoc_castSucc]
          refine Fin.lastCases ?_ ?_ j
          · simp [Fin.snoc_last]
          · intro j'
            simp only [Fin.snoc_castSucc]
            refine Fin.lastCases ?_ ?_ j'
            · simp [Fin.snoc_last]
            · intro j''
              simp [Fin.snoc_castSucc]
      rw [hcomp])

/-- Helper to build a `DefPred l` evaluating `nbhd_p` at variable indices `(iX, iz)`. -/
def mkNbhdPred {l : ℕ} (nbhd_p : DefPred (k_x + 1))
    (iX : Fin k_x → Fin l) (iz : Fin l) : DefPred l :=
  (nbhd_p.relabel (Fin.snoc iX iz)).ofEquiv
    (fun n G xs => evalNbhd nbhd_p G (xs ∘ iX) (xs iz))
    (by
      intro n G xs
      dsimp only [DefPred.relabel, evalNbhd]
      have hcomp : xs ∘ Fin.snoc iX iz = Fin.snoc (xs ∘ iX) (xs iz) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc]
      rw [hcomp])

/-- Clean neighbourhood `A(r, X) = {z ∈ N_X | ∀ i, z ≠ r i}`. -/
def inA (nbhd_p : DefPred (k_x + 1)) {n : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin k_r → Fin n) (X : Fin k_x → Fin n) (z : Fin n) : Prop :=
  evalNbhd nbhd_p G X z ∧ ∀ i : Fin k_r, z ≠ r i

/-- `inA` as a `DefPred l`. -/
def mkInAPred {l : ℕ} (nbhd_p : DefPred (k_x + 1))
    (ir : Fin k_r → Fin l) (iX : Fin k_x → Fin l) (iz : Fin l) : DefPred l :=
  ((mkNbhdPred nbhd_p iX iz).and (DefPred.finAnd (fun i => (DefPred.eq iz (ir i)).not))).ofEquiv
    (fun n G xs => inA nbhd_p G (xs ∘ ir) (xs ∘ iX) (xs iz))
    (by
      intro n G xs
      simp [mkNbhdPred, DefPred.and, DefPred.finAnd, DefPred.not, DefPred.eq, inA])

/-- Domain `D_a`: `z ∈ A(r, X) ∧ S(r; d0, x0, z)`. -/
def inDom (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin (kParam k_r k_x) → Fin n) (z : Fin n) : Prop :=
  inA nbhd_p G (rOf a) (xOf a) z ∧ evalRel rel_p G (rOf a) (d0Of a) (x0Of a) z

/-- `inDom` at an arbitrary context `l` given index map `ia : Fin (kParam k_r k_x) → Fin l` and `iz`. -/
def mkInDomPred {l : ℕ} (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    (ia : Fin (kParam k_r k_x) → Fin l) (iz : Fin l) : DefPred l :=
  ((mkInAPred nbhd_p (rOf ia) (xOf ia) iz).and
    (mkRelPred rel_p (rOf ia) (d0Of ia) (x0Of ia) iz)).ofEquiv
    (fun n G xs => inDom nbhd_p rel_p G (xs ∘ ia) (xs iz))
    (by
      intro n G xs
      simp only [DefPred.and, mkInAPred, mkRelPred, DefPred.ofEquiv_pred, inDom]
      rfl)

@[simp] lemma mkInDomPred_pred {l : ℕ} (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    (ia : Fin (kParam k_r k_x) → Fin l) (iz : Fin l) (n : ℕ) (G : SimpleGraph (Fin n)) (xs : Fin l → Fin n) :
    (mkInDomPred nbhd_p rel_p ia iz).pred n G xs = inDom nbhd_p rel_p G (xs ∘ ia) (xs iz) := rfl

@[simp] lemma mkRelPred_pred {l : ℕ} (rel_p : DefPred (k_r + 3))
    (ir : Fin k_r → Fin l) (iv ix iy : Fin l) (n : ℕ) (G : SimpleGraph (Fin n)) (xs : Fin l → Fin n) :
    (mkRelPred rel_p ir iv ix iy).pred n G xs = evalRel rel_p G (xs ∘ ir) (xs iv) (xs ix) (xs iy) := rfl

@[simp] lemma mkInAPred_pred {l : ℕ} (nbhd_p : DefPred (k_x + 1))
    (ir : Fin k_r → Fin l) (iX : Fin k_x → Fin l) (iz : Fin l) (n : ℕ) (G : SimpleGraph (Fin n)) (xs : Fin l → Fin n) :
    (mkInAPred nbhd_p ir iX iz).pred n G xs = inA nbhd_p G (xs ∘ ir) (xs ∘ iX) (xs iz) := rfl

/-- `domPred`: `DefPred (kParam k_r k_x + 1)` defining `inDom G a z`. -/
def domPred (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3)) :
    DefPred (kParam k_r k_x + 1) :=
  (mkInDomPred nbhd_p rel_p Fin.castSucc (Fin.last _)).ofEquiv
    (fun n G xs => inDom nbhd_p rel_p G (Fin.init xs) (xs (Fin.last _)))
    (by intro n G xs; rfl)

/-- `memPred`: `DefPred (kParam k_r k_x + 2)` defining `S(r; v, x0, x)`. -/
def memPred (rel_p : DefPred (k_r + 3)) : DefPred (kParam k_r k_x + 2) :=
  (mkRelPred rel_p
    (rOf (fun i => i.castSucc.castSucc))
    (Fin.last (kParam k_r k_x)).castSucc
    (x0Of (fun i => i.castSucc.castSucc))
    (Fin.last (kParam k_r k_x + 1))).ofEquiv
    (fun n G xs =>
      evalRel rel_p G (rOf (Fin.init (Fin.init xs)))
        (xs (Fin.last _).castSucc) (x0Of (Fin.init (Fin.init xs))) (xs (Fin.last _)))
    (by intro n G xs; rfl)

/-- `inNStar`: `(S(r; sOrd, x0, x) ∧ z = x) ∨ (z ≠ x ∧ S(r; vOrd, x, z))`. -/
def inNStar (rel_p : DefPred (k_r + 3)) {n : ℕ} (G : SimpleGraph (Fin n))
    (a : Fin (kParam k_r k_x) → Fin n) (x z : Fin n) : Prop :=
  (evalRel rel_p G (rOf a) (sOrdOf a) (x0Of a) x ∧ z = x) ∨
  (z ≠ x ∧ evalRel rel_p G (rOf a) (vOrdOf a) x z)

def mkInNStarPred {l : ℕ} (rel_p : DefPred (k_r + 3))
    (ia : Fin (kParam k_r k_x) → Fin l) (ix iz : Fin l) : DefPred l :=
  (((mkRelPred rel_p (rOf ia) (sOrdOf ia) (x0Of ia) ix).and (DefPred.eq iz ix)).or
    ((DefPred.eq iz ix).not.and (mkRelPred rel_p (rOf ia) (vOrdOf ia) ix iz))).ofEquiv
    (fun n G xs => inNStar rel_p G (xs ∘ ia) (xs ix) (xs iz))
    (by
      intro n G xs
      simp only [DefPred.or, DefPred.and, DefPred.not, DefPred.eq, mkRelPred, DefPred.ofEquiv_pred,
        inNStar]
      rfl)

@[simp] lemma mkInNStarPred_pred {l : ℕ} (rel_p : DefPred (k_r + 3))
    (ia : Fin (kParam k_r k_x) → Fin l) (ix iz : Fin l) (n : ℕ) (G : SimpleGraph (Fin n)) (xs : Fin l → Fin n) :
    (mkInNStarPred rel_p ia ix iz).pred n G xs = inNStar rel_p G (xs ∘ ia) (xs ix) (xs iz) := rfl

/-- `ltRel`: strict subset order on `N*(x)` restricted to `D_a`. -/
def ltRel (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin (kParam k_r k_x) → Fin n) (x y : Fin n) : Prop :=
  (∀ z : Fin n, inDom nbhd_p rel_p G a z → inNStar rel_p G a x z → inNStar rel_p G a y z) ∧
  (∃ z : Fin n, inDom nbhd_p rel_p G a z ∧ inNStar rel_p G a y z ∧ ¬ inNStar rel_p G a x z)

def mkLtPred {l : ℕ} (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    (ia : Fin (kParam k_r k_x) → Fin l) (ix iy : Fin l) : DefPred l :=
  let ia' : Fin (kParam k_r k_x) → Fin (l + 1) := fun i => (ia i).castSucc
  let pAll := ((mkInDomPred nbhd_p rel_p ia' (Fin.last l)).imp
    ((mkInNStarPred rel_p ia' ix.castSucc (Fin.last l)).imp
      (mkInNStarPred rel_p ia' iy.castSucc (Fin.last l)))).all
  let pEx := ((mkInDomPred nbhd_p rel_p ia' (Fin.last l)).and
    ((mkInNStarPred rel_p ia' iy.castSucc (Fin.last l)).and
      (mkInNStarPred rel_p ia' ix.castSucc (Fin.last l)).not)).ex
  (pAll.and pEx).ofEquiv
    (fun n G xs => ltRel nbhd_p rel_p G (xs ∘ ia) (xs ix) (xs iy))
    (by
      intro n G xs
      dsimp only [pAll, pEx, DefPred.and, DefPred.all, DefPred.ex, DefPred.imp, DefPred.not, ltRel]
      have hcomp : ∀ z : Fin n, (Fin.snoc xs z ∘ ia') = xs ∘ ia := by
        intro z; funext i; simp [ia', Fin.snoc_castSucc]
      simp only [mkInDomPred_pred, mkInNStarPred_pred, hcomp, Fin.snoc_last, Fin.snoc_castSucc])

@[simp] lemma mkLtPred_pred {l : ℕ} (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    (ia : Fin (kParam k_r k_x) → Fin l) (ix iy : Fin l) (n : ℕ) (G : SimpleGraph (Fin n)) (xs : Fin l → Fin n) :
    (mkLtPred nbhd_p rel_p ia ix iy).pred n G xs = ltRel nbhd_p rel_p G (xs ∘ ia) (xs ix) (xs iy) := rfl

/-- `ltPred`: `DefPred (kParam k_r k_x + 2)` defining `ltRel G a x y`. -/
def ltPred (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3)) :
    DefPred (kParam k_r k_x + 2) :=
  (mkLtPred nbhd_p rel_p (fun i => i.castSucc.castSucc)
    (Fin.last (kParam k_r k_x)).castSucc (Fin.last (kParam k_r k_x + 1))).ofEquiv
    (fun n G xs =>
      ltRel nbhd_p rel_p G (Fin.init (Fin.init xs))
        (xs (Fin.last _).castSucc) (xs (Fin.last _)))
    (by intro n G xs; rfl)

/-- Layer membership `u ∈ L_a(x)`: `u ∈ A(r, X) ∧ ¬ u ∈ D_a ∧ S(r; wTow, x, u)`. -/
def inLayer (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin (kParam k_r k_x) → Fin n) (x u : Fin n) : Prop :=
  inA nbhd_p G (rOf a) (xOf a) u ∧ ¬ inDom nbhd_p rel_p G a u ∧
  evalRel rel_p G (rOf a) (wTowOf a) x u

def mkInLayerPred {l : ℕ} (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    (ia : Fin (kParam k_r k_x) → Fin l) (ix iu : Fin l) : DefPred l :=
  ((mkInAPred nbhd_p (rOf ia) (xOf ia) iu).and
    ((mkInDomPred nbhd_p rel_p ia iu).not.and
      (mkRelPred rel_p (rOf ia) (wTowOf ia) ix iu))).ofEquiv
    (fun n G xs => inLayer nbhd_p rel_p G (xs ∘ ia) (xs ix) (xs iu))
    (by
      intro n G xs
      simp only [DefPred.and, DefPred.not, mkInAPred, mkInDomPred, mkRelPred, DefPred.ofEquiv_pred,
        inLayer]
      rfl)

@[simp] lemma mkInLayerPred_pred {l : ℕ} (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    (ia : Fin (kParam k_r k_x) → Fin l) (ix iu : Fin l) (n : ℕ) (G : SimpleGraph (Fin n)) (xs : Fin l → Fin n) :
    (mkInLayerPred nbhd_p rel_p ia ix iu).pred n G xs = inLayer nbhd_p rel_p G (xs ∘ ia) (xs ix) (xs iu) := rfl

/-- Base validity of a power-set tower parameter tuple `a` (before maximality). -/
def validBase (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin (kParam k_r k_x) → Fin n) : Prop :=
  -- (1) r is injective
  (∀ i j : Fin k_r, i ≠ j → rOf a i ≠ rOf a j) ∧
  -- (2) x0 ∉ A(r, X) and x0 ∉ range r
  (¬ inA nbhd_p G (rOf a) (xOf a) (x0Of a) ∧ ∀ i : Fin k_r, x0Of a ≠ rOf a i) ∧
  -- (3) D_a is nonempty
  (∃ x : Fin n, inDom nbhd_p rel_p G a x) ∧
  -- (4) ltRel is a strict linear order on D_a
  (∀ x : Fin n, inDom nbhd_p rel_p G a x → ¬ ltRel nbhd_p rel_p G a x x) ∧
  (∀ x y z : Fin n, inDom nbhd_p rel_p G a x → inDom nbhd_p rel_p G a y →
    inDom nbhd_p rel_p G a z → ltRel nbhd_p rel_p G a x y →
    ltRel nbhd_p rel_p G a y z → ltRel nbhd_p rel_p G a x z) ∧
  (∀ x y : Fin n, inDom nbhd_p rel_p G a x → inDom nbhd_p rel_p G a y →
    ltRel nbhd_p rel_p G a x y ∨ x = y ∨ ltRel nbhd_p rel_p G a y x) ∧
  -- (5) Layers L_a(x) are pairwise disjoint across distinct x ∈ D_a
  (∀ x y u : Fin n, inDom nbhd_p rel_p G a x → inDom nbhd_p rel_p G a y → x ≠ y →
    inLayer nbhd_p rel_p G a x u → ¬ inLayer nbhd_p rel_p G a y u) ∧
  -- (6) Minimum element x of D_a has |L_a(x)| = 1
  (∀ x : Fin n, inDom nbhd_p rel_p G a x →
    (∀ z : Fin n, inDom nbhd_p rel_p G a z → ¬ ltRel nbhd_p rel_p G a z x) →
    ∃ u : Fin n, inLayer nbhd_p rel_p G a x u ∧
      ∀ u' : Fin n, inLayer nbhd_p rel_p G a x u' → u' = u) ∧
  -- (7) Consecutive x < y in D_a satisfy power-set bijection via S(r; wMem, ·, ·)
  (∀ x y : Fin n, inDom nbhd_p rel_p G a x → inDom nbhd_p rel_p G a y →
    ltRel nbhd_p rel_p G a x y →
    (∀ z : Fin n, inDom nbhd_p rel_p G a z →
      ¬ (ltRel nbhd_p rel_p G a x z ∧ ltRel nbhd_p rel_p G a z y)) →
    (∃ b0 : Fin n, inLayer nbhd_p rel_p G a y b0 ∧
      ∀ u : Fin n, inLayer nbhd_p rel_p G a x u → ¬ evalRel rel_p G (rOf a) (wMemOf a) b0 u) ∧
    (∀ b u : Fin n, inLayer nbhd_p rel_p G a y b → inLayer nbhd_p rel_p G a x u →
      ∃ b' : Fin n, inLayer nbhd_p rel_p G a y b' ∧
        ∀ w : Fin n, inLayer nbhd_p rel_p G a x w →
          (evalRel rel_p G (rOf a) (wMemOf a) b' w ↔
            (evalRel rel_p G (rOf a) (wMemOf a) b w ∨ w = u))) ∧
    (∀ b1 b2 : Fin n, inLayer nbhd_p rel_p G a y b1 → inLayer nbhd_p rel_p G a y b2 →
      (∀ u : Fin n, inLayer nbhd_p rel_p G a x u →
        (evalRel rel_p G (rOf a) (wMemOf a) b1 u ↔ evalRel rel_p G (rOf a) (wMemOf a) b2 u)) →
      b1 = b2))

/-- `validBase` is first-order definable! -/
def mkValidBasePred {l : ℕ} (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    (ia : Fin (kParam k_r k_x) → Fin l) : DefPred l :=
  let c1 : DefPred l :=
    DefPred.finAnd (fun i : Fin k_r =>
      DefPred.finAnd (fun j : Fin k_r =>
        if i = j then DefPred.top else (DefPred.eq (rOf ia i) (rOf ia j)).not))
  let c2 : DefPred l :=
    (mkInAPred nbhd_p (rOf ia) (xOf ia) (x0Of ia)).not.and
      (DefPred.finAnd (fun i : Fin k_r => (DefPred.eq (x0Of ia) (rOf ia i)).not))
  let c3 : DefPred l :=
    (mkInDomPred nbhd_p rel_p (fun i => (ia i).castSucc) (Fin.last l)).ex
  let c4a : DefPred l :=
    let ia1 := fun i => (ia i).castSucc
    ((mkInDomPred nbhd_p rel_p ia1 (Fin.last l)).imp
      (mkLtPred nbhd_p rel_p ia1 (Fin.last l) (Fin.last l)).not).all
  let c4b : DefPred l :=
    let ia3 := fun i => (ia i).castSucc.castSucc.castSucc
    let ix := (Fin.last l).castSucc.castSucc
    let iy := (Fin.last (l + 1)).castSucc
    let iz := Fin.last (l + 2)
    ((mkInDomPred nbhd_p rel_p ia3 ix).imp
      ((mkInDomPred nbhd_p rel_p ia3 iy).imp
        ((mkInDomPred nbhd_p rel_p ia3 iz).imp
          ((mkLtPred nbhd_p rel_p ia3 ix iy).imp
            ((mkLtPred nbhd_p rel_p ia3 iy iz).imp
              (mkLtPred nbhd_p rel_p ia3 ix iz)))))).all.all.all
  let c4c : DefPred l :=
    let ia2 := fun i => (ia i).castSucc.castSucc
    let ix := (Fin.last l).castSucc
    let iy := Fin.last (l + 1)
    ((mkInDomPred nbhd_p rel_p ia2 ix).imp
      ((mkInDomPred nbhd_p rel_p ia2 iy).imp
        ((mkLtPred nbhd_p rel_p ia2 ix iy).or
          ((DefPred.eq ix iy).or (mkLtPred nbhd_p rel_p ia2 iy ix))))).all.all
  let c5 : DefPred l :=
    let ia3 := fun i => (ia i).castSucc.castSucc.castSucc
    let ix := (Fin.last l).castSucc.castSucc
    let iy := (Fin.last (l + 1)).castSucc
    let iu := Fin.last (l + 2)
    ((mkInDomPred nbhd_p rel_p ia3 ix).imp
      ((mkInDomPred nbhd_p rel_p ia3 iy).imp
        ((DefPred.eq ix iy).not.imp
          ((mkInLayerPred nbhd_p rel_p ia3 ix iu).imp
            (mkInLayerPred nbhd_p rel_p ia3 iy iu).not)))).all.all.all
  let c6 : DefPred l :=
    let ia1 := fun i => (ia i).castSucc
    let ix1 := Fin.last l
    let isMin : DefPred (l + 1) :=
      let ia2 := fun i => (ia1 i).castSucc
      let iz := Fin.last (l + 1)
      ((mkInDomPred nbhd_p rel_p ia2 iz).imp
        (mkLtPred nbhd_p rel_p ia2 iz ix1.castSucc).not).all
    let hasUniq : DefPred (l + 1) :=
      let ia2 := fun i => (ia1 i).castSucc
      let iu := Fin.last (l + 1)
      let ia3 := fun i => (ia2 i).castSucc
      let iu' := Fin.last (l + 2)
      ((mkInLayerPred nbhd_p rel_p ia2 ix1.castSucc iu).and
        (((mkInLayerPred nbhd_p rel_p ia3 ix1.castSucc.castSucc iu').imp
          (DefPred.eq iu' iu.castSucc)).all)).ex
    ((mkInDomPred nbhd_p rel_p ia1 ix1).imp (isMin.imp hasUniq)).all
  let c7 : DefPred l :=
    let ia2 := fun i => (ia i).castSucc.castSucc
    let ix := (Fin.last l).castSucc
    let iy := Fin.last (l + 1)
    let isConsec : DefPred (l + 2) :=
      let ia3 := fun i => (ia2 i).castSucc
      let iz := Fin.last (l + 2)
      ((mkInDomPred nbhd_p rel_p ia3 iz).imp
        ((mkLtPred nbhd_p rel_p ia3 ix.castSucc iz).and
          (mkLtPred nbhd_p rel_p ia3 iz iy.castSucc)).not).all
    let pEmpty : DefPred (l + 2) :=
      let ia3 := fun i => (ia2 i).castSucc
      let ib0 := Fin.last (l + 2)
      let ia4 := fun i => (ia3 i).castSucc
      let iu := Fin.last (l + 3)
      ((mkInLayerPred nbhd_p rel_p ia3 iy.castSucc ib0).and
        (((mkInLayerPred nbhd_p rel_p ia4 ix.castSucc.castSucc iu).imp
          (mkRelPred rel_p (rOf ia4) (wMemOf ia4) ib0.castSucc iu).not).all)).ex
    let pAdd : DefPred (l + 2) :=
      let ia4 := fun i => (ia2 i).castSucc.castSucc
      let ib := (Fin.last (l + 2)).castSucc
      let iu := Fin.last (l + 3)
      let ia5 := fun i => (ia4 i).castSucc
      let ib' := Fin.last (l + 4)
      let ia6 := fun i => (ia5 i).castSucc
      let iw := Fin.last (l + 5)
      ((mkInLayerPred nbhd_p rel_p ia4 iy.castSucc.castSucc ib).imp
        ((mkInLayerPred nbhd_p rel_p ia4 ix.castSucc.castSucc iu).imp
          (((mkInLayerPred nbhd_p rel_p ia5 iy.castSucc.castSucc.castSucc ib').and
            (((mkInLayerPred nbhd_p rel_p ia6 ix.castSucc.castSucc.castSucc.castSucc iw).imp
              ((mkRelPred rel_p (rOf ia6) (wMemOf ia6) ib'.castSucc iw).iff
                ((mkRelPred rel_p (rOf ia6) (wMemOf ia6) ib.castSucc.castSucc iw).or
                  (DefPred.eq iw iu.castSucc.castSucc)))).all)).ex))).all.all
    let pExt : DefPred (l + 2) :=
      let ia4 := fun i => (ia2 i).castSucc.castSucc
      let ib1 := (Fin.last (l + 2)).castSucc
      let ib2 := Fin.last (l + 3)
      let ia5 := fun i => (ia4 i).castSucc
      let iu := Fin.last (l + 4)
      ((mkInLayerPred nbhd_p rel_p ia4 iy.castSucc.castSucc ib1).imp
        ((mkInLayerPred nbhd_p rel_p ia4 iy.castSucc.castSucc ib2).imp
          ((((mkInLayerPred nbhd_p rel_p ia5 ix.castSucc.castSucc.castSucc iu).imp
              ((mkRelPred rel_p (rOf ia5) (wMemOf ia5) ib1.castSucc iu).iff
                (mkRelPred rel_p (rOf ia5) (wMemOf ia5) ib2.castSucc iu))).all).imp
            (DefPred.eq ib1 ib2)))).all.all
    ((mkInDomPred nbhd_p rel_p ia2 ix).imp
      ((mkInDomPred nbhd_p rel_p ia2 iy).imp
        ((mkLtPred nbhd_p rel_p ia2 ix iy).imp
          (isConsec.imp (pEmpty.and (pAdd.and pExt)))))).all.all
  (c1.and (c2.and (c3.and (c4a.and (c4b.and (c4c.and (c5.and (c6.and c7)))))))).ofEquiv
    (fun n G xs => validBase nbhd_p rel_p G (xs ∘ ia))
    (by
      intro n G xs
      dsimp only [c1, c2, c3, c4a, c4b, c4c, c5, c6, c7,
        DefPred.and, DefPred.or, DefPred.imp, DefPred.iff, DefPred.not, DefPred.all,
        DefPred.ex, DefPred.finAnd, DefPred.eq, DefPred.top, validBase]
      have h1 : ∀ z, (Fin.snoc xs z ∘ fun i => (ia i).castSucc) = xs ∘ ia := by
        intro z; funext i; simp [Fin.snoc_castSucc]
      have h2 : ∀ z1 z2, (Fin.snoc (Fin.snoc xs z1) z2 ∘ fun i => (ia i).castSucc.castSucc) = xs ∘ ia := by
        intro z1 z2; funext i; simp [Fin.snoc_castSucc]
      have h3 : ∀ z1 z2 z3,
          (Fin.snoc (Fin.snoc (Fin.snoc xs z1) z2) z3 ∘ fun i => (ia i).castSucc.castSucc.castSucc) = xs ∘ ia := by
        intro z1 z2 z3; funext i; simp [Fin.snoc_castSucc]
      have h4 : ∀ z1 z2 z3 z4,
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z1) z2) z3) z4 ∘
            fun i => (ia i).castSucc.castSucc.castSucc.castSucc) = xs ∘ ia := by
        intro z1 z2 z3 z4; funext i; simp [Fin.snoc_castSucc]
      have h5 : ∀ z1 z2 z3 z4 z5,
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z1) z2) z3) z4) z5 ∘
            fun i => (ia i).castSucc.castSucc.castSucc.castSucc.castSucc) = xs ∘ ia := by
        intro z1 z2 z3 z4 z5; funext i; simp [Fin.snoc_castSucc]
      have h6 : ∀ z1 z2 z3 z4 z5 z6,
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z1) z2) z3) z4) z5) z6 ∘
            fun i => (ia i).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) = xs ∘ ia := by
        intro z1 z2 z3 z4 z5 z6; funext i; simp [Fin.snoc_castSucc]
      have hr4 : ∀ z1 z2 z3 z4,
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z1) z2) z3) z4 ∘
            rOf (fun i => (ia i).castSucc.castSucc.castSucc.castSucc)) = rOf (xs ∘ ia) := by
        intro z1 z2 z3 z4; funext i; simp [rOf, Fin.snoc_castSucc]
      have hr5 : ∀ z1 z2 z3 z4 z5,
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z1) z2) z3) z4) z5 ∘
            rOf (fun i => (ia i).castSucc.castSucc.castSucc.castSucc.castSucc)) = rOf (xs ∘ ia) := by
        intro z1 z2 z3 z4 z5; funext i; simp [rOf, Fin.snoc_castSucc]
      have hr6 : ∀ z1 z2 z3 z4 z5 z6,
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z1) z2) z3) z4) z5) z6 ∘
            rOf (fun i => (ia i).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)) = rOf (xs ∘ ia) := by
        intro z1 z2 z3 z4 z5 z6; funext i; simp [rOf, Fin.snoc_castSucc]
      have hw4 : ∀ z1 z2 z3 z4 : Fin n,
          (Fin.snoc (α := fun _ => Fin n)
            (Fin.snoc (α := fun _ => Fin n)
              (Fin.snoc (α := fun _ => Fin n)
                (Fin.snoc (α := fun _ => Fin n) xs z1) z2) z3) z4)
            (wMemOf (fun i => (ia i).castSucc.castSucc.castSucc.castSucc)) = wMemOf (xs ∘ ia) := by
        intro z1 z2 z3 z4; simp [wMemOf, Fin.snoc_castSucc]
      have hw5 : ∀ z1 z2 z3 z4 z5 : Fin n,
          (Fin.snoc (α := fun _ => Fin n)
            (Fin.snoc (α := fun _ => Fin n)
              (Fin.snoc (α := fun _ => Fin n)
                (Fin.snoc (α := fun _ => Fin n)
                  (Fin.snoc (α := fun _ => Fin n) xs z1) z2) z3) z4) z5)
            (wMemOf (fun i => (ia i).castSucc.castSucc.castSucc.castSucc.castSucc)) = wMemOf (xs ∘ ia) := by
        intro z1 z2 z3 z4 z5; simp [wMemOf, Fin.snoc_castSucc]
      have hw6 : ∀ z1 z2 z3 z4 z5 z6 : Fin n,
          (Fin.snoc (α := fun _ => Fin n)
            (Fin.snoc (α := fun _ => Fin n)
              (Fin.snoc (α := fun _ => Fin n)
                (Fin.snoc (α := fun _ => Fin n)
                  (Fin.snoc (α := fun _ => Fin n)
                    (Fin.snoc (α := fun _ => Fin n) xs z1) z2) z3) z4) z5) z6)
            (wMemOf (fun i => (ia i).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)) = wMemOf (xs ∘ ia) := by
        intro z1 z2 z3 z4 z5 z6; simp [wMemOf, Fin.snoc_castSucc]
      have hro : (xs ∘ rOf ia) = rOf (xs ∘ ia) := rfl
      have hxo : (xs ∘ xOf ia) = xOf (xs ∘ ia) := rfl
      refine and_congr ?_ ?_
      · constructor
        · intro h i j hij
          have := h i j
          simpa [hij, rOf] using this
        · intro h i j
          by_cases hij : i = j
          · simp [hij]
          · simpa [hij, rOf] using h i j hij
      · simp only [mkInAPred_pred, mkInDomPred_pred, mkLtPred_pred, mkInLayerPred_pred, mkRelPred_pred,
          h1, h2, h3, h4, h5, h6, hr4, hr5, hr6, hw4, hw5, hw6, hro, hxo, Fin.snoc_last, Fin.snoc_castSucc]
        rfl)

@[simp] lemma mkValidBasePred_pred {l : ℕ} (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    (ia : Fin (kParam k_r k_x) → Fin l) (n : ℕ) (G : SimpleGraph (Fin n)) (xs : Fin l → Fin n) :
    (mkValidBasePred nbhd_p rel_p ia).pred n G xs = validBase nbhd_p rel_p G (xs ∘ ia) := rfl

/-- `biggerDom G a a'`: there exist `r_cmp, v` such that `S(r_cmp; v, ·, ·)` witnesses a
non-surjective injection from `D_a \ D_{a'}` into `D_{a'} \ D_a`. -/
def biggerDom (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    {n : ℕ} (G : SimpleGraph (Fin n)) (a a' : Fin (kParam k_r k_x) → Fin n) : Prop :=
  ∃ (r_cmp : Fin k_r → Fin n) (v : Fin n),
    (∀ x : Fin n, inDom nbhd_p rel_p G a x → ¬ inDom nbhd_p rel_p G a' x →
      ∃ y : Fin n, inDom nbhd_p rel_p G a' y ∧ ¬ inDom nbhd_p rel_p G a y ∧
        evalRel rel_p G r_cmp v x y ∧
        ∀ y' : Fin n, inDom nbhd_p rel_p G a' y' → ¬ inDom nbhd_p rel_p G a y' →
          evalRel rel_p G r_cmp v x y' → y' = y) ∧
    (∀ y x1 x2 : Fin n, inDom nbhd_p rel_p G a' y → ¬ inDom nbhd_p rel_p G a y →
      inDom nbhd_p rel_p G a x1 → ¬ inDom nbhd_p rel_p G a' x1 →
      inDom nbhd_p rel_p G a x2 → ¬ inDom nbhd_p rel_p G a' x2 →
      evalRel rel_p G r_cmp v x1 y → evalRel rel_p G r_cmp v x2 y → x1 = x2) ∧
    (∃ y0 : Fin n, inDom nbhd_p rel_p G a' y0 ∧ ¬ inDom nbhd_p rel_p G a y0 ∧
      ∀ x : Fin n, inDom nbhd_p rel_p G a x → ¬ inDom nbhd_p rel_p G a' x →
        ¬ evalRel rel_p G r_cmp v x y0)

def mkBiggerDomPred {l : ℕ} (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    (ia ia' : Fin (kParam k_r k_x) → Fin l) : DefPred l :=
  let ia_r : Fin (kParam k_r k_x) → Fin (l + k_r) := fun i => Fin.castAdd k_r (ia i)
  let ia'_r : Fin (kParam k_r k_x) → Fin (l + k_r) := fun i => Fin.castAdd k_r (ia' i)
  let ir_r : Fin k_r → Fin (l + k_r) := fun i => Fin.natAdd l i
  let body : DefPred (l + k_r + 1) :=
    let ia1 := fun i => (ia_r i).castSucc
    let ia'1 := fun i => (ia'_r i).castSucc
    let ir1 := fun i => (ir_r i).castSucc
    let iv1 := Fin.last (l + k_r)
    let p1 : DefPred (l + k_r + 1) :=
      let ia2 := fun i => (ia1 i).castSucc
      let ia'2 := fun i => (ia'1 i).castSucc
      let ix := Fin.last (l + k_r + 1)
      let ia3 := fun i => (ia2 i).castSucc
      let ia'3 := fun i => (ia'2 i).castSucc
      let ir3 := fun i => (ir1 i).castSucc.castSucc
      let iv3 := iv1.castSucc.castSucc
      let iy := Fin.last (l + k_r + 2)
      let ia4 := fun i => (ia3 i).castSucc
      let ia'4 := fun i => (ia'3 i).castSucc
      let ir4 := fun i => (ir3 i).castSucc
      let iv4 := iv3.castSucc
      let iy' := Fin.last (l + k_r + 3)
      ((mkInDomPred nbhd_p rel_p ia2 ix).imp
        ((mkInDomPred nbhd_p rel_p ia'2 ix).not.imp
          (((mkInDomPred nbhd_p rel_p ia'3 iy).and
            ((mkInDomPred nbhd_p rel_p ia3 iy).not.and
              ((mkRelPred rel_p ir3 iv3 ix.castSucc iy).and
                (((mkInDomPred nbhd_p rel_p ia'4 iy').imp
                  ((mkInDomPred nbhd_p rel_p ia4 iy').not.imp
                    ((mkRelPred rel_p ir4 iv4 ix.castSucc.castSucc iy').imp
                      (DefPred.eq iy' iy.castSucc)))).all)))).ex))).all
    let p2 : DefPred (l + k_r + 1) :=
      let ia4 := fun i => (ia1 i).castSucc.castSucc.castSucc
      let ia'4 := fun i => (ia'1 i).castSucc.castSucc.castSucc
      let ir4 := fun i => (ir1 i).castSucc.castSucc.castSucc
      let iv4 := iv1.castSucc.castSucc.castSucc
      let iy := (Fin.last (l + k_r + 1)).castSucc.castSucc
      let ix1 := (Fin.last (l + k_r + 2)).castSucc
      let ix2 := Fin.last (l + k_r + 3)
      ((mkInDomPred nbhd_p rel_p ia'4 iy).imp
        ((mkInDomPred nbhd_p rel_p ia4 iy).not.imp
          ((mkInDomPred nbhd_p rel_p ia4 ix1).imp
            ((mkInDomPred nbhd_p rel_p ia'4 ix1).not.imp
              ((mkInDomPred nbhd_p rel_p ia4 ix2).imp
                ((mkInDomPred nbhd_p rel_p ia'4 ix2).not.imp
                  ((mkRelPred rel_p ir4 iv4 ix1 iy).imp
                    ((mkRelPred rel_p ir4 iv4 ix2 iy).imp
                      (DefPred.eq ix1 ix2))))))))).all.all.all
    let p3 : DefPred (l + k_r + 1) :=
      let ia2 := fun i => (ia1 i).castSucc
      let ia'2 := fun i => (ia'1 i).castSucc
      let iy0 := Fin.last (l + k_r + 1)
      let ia3 := fun i => (ia2 i).castSucc
      let ia'3 := fun i => (ia'2 i).castSucc
      let ir3 := fun i => (ir1 i).castSucc.castSucc
      let iv3 := iv1.castSucc.castSucc
      let ix := Fin.last (l + k_r + 2)
      ((mkInDomPred nbhd_p rel_p ia'2 iy0).and
        ((mkInDomPred nbhd_p rel_p ia2 iy0).not.and
          (((mkInDomPred nbhd_p rel_p ia3 ix).imp
            ((mkInDomPred nbhd_p rel_p ia'3 ix).not.imp
              (mkRelPred rel_p ir3 iv3 ix iy0.castSucc).not)).all))).ex
    p1.and (p2.and p3)
  (DefPred.exMany k_r body.ex).ofEquiv
    (fun n G xs => biggerDom nbhd_p rel_p G (xs ∘ ia) (xs ∘ ia'))
    (by
      intro n G xs
      rw [DefPred.exMany_pred]
      dsimp only [DefPred.ex, body, DefPred.and, DefPred.all, DefPred.imp, DefPred.not, DefPred.eq,
        biggerDom]
      simp only [ia_r, ia'_r, ir_r, mkInDomPred_pred, mkRelPred_pred]
      refine exists_congr fun r_cmp => exists_congr fun v => ?_
      have h2 : ∀ z1 z2, (Fin.snoc (Fin.snoc (DefPred.appendVec xs r_cmp) z1) z2 ∘
          fun i => (Fin.castAdd k_r (ia i)).castSucc.castSucc) = xs ∘ ia := by
        intro z1 z2; funext i; simp [Fin.snoc_castSucc, DefPred.appendVec_castAdd]
      have h2' : ∀ z1 z2, (Fin.snoc (Fin.snoc (DefPred.appendVec xs r_cmp) z1) z2 ∘
          fun i => (Fin.castAdd k_r (ia' i)).castSucc.castSucc) = xs ∘ ia' := by
        intro z1 z2; funext i; simp [Fin.snoc_castSucc, DefPred.appendVec_castAdd]
      have h3 : ∀ z1 z2 z3, (Fin.snoc (Fin.snoc (Fin.snoc (DefPred.appendVec xs r_cmp) z1) z2) z3 ∘
          fun i => (Fin.castAdd k_r (ia i)).castSucc.castSucc.castSucc) = xs ∘ ia := by
        intro z1 z2 z3; funext i; simp [Fin.snoc_castSucc, DefPred.appendVec_castAdd]
      have h3' : ∀ z1 z2 z3, (Fin.snoc (Fin.snoc (Fin.snoc (DefPred.appendVec xs r_cmp) z1) z2) z3 ∘
          fun i => (Fin.castAdd k_r (ia' i)).castSucc.castSucc.castSucc) = xs ∘ ia' := by
        intro z1 z2 z3; funext i; simp [Fin.snoc_castSucc, DefPred.appendVec_castAdd]
      have h4 : ∀ z1 z2 z3 z4, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (DefPred.appendVec xs r_cmp) z1) z2) z3) z4 ∘
          fun i => (Fin.castAdd k_r (ia i)).castSucc.castSucc.castSucc.castSucc) = xs ∘ ia := by
        intro z1 z2 z3 z4; funext i; simp [Fin.snoc_castSucc, DefPred.appendVec_castAdd]
      have h4' : ∀ z1 z2 z3 z4, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (DefPred.appendVec xs r_cmp) z1) z2) z3) z4 ∘
          fun i => (Fin.castAdd k_r (ia' i)).castSucc.castSucc.castSucc.castSucc) = xs ∘ ia' := by
        intro z1 z2 z3 z4; funext i; simp [Fin.snoc_castSucc, DefPred.appendVec_castAdd]
      have hr3 : ∀ z1 z2 z3, (Fin.snoc (Fin.snoc (Fin.snoc (DefPred.appendVec xs r_cmp) z1) z2) z3 ∘
          fun i => (Fin.natAdd l i).castSucc.castSucc.castSucc) = r_cmp := by
        intro z1 z2 z3; funext i; simp only [Function.comp_apply, Fin.snoc_castSucc, DefPred.appendVec_natAdd]
      have hr4 : ∀ z1 z2 z3 z4, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (DefPred.appendVec xs r_cmp) z1) z2) z3) z4 ∘
          fun i => (Fin.natAdd l i).castSucc.castSucc.castSucc.castSucc) = r_cmp := by
        intro z1 z2 z3 z4; funext i; simp only [Function.comp_apply, Fin.snoc_castSucc, DefPred.appendVec_natAdd]
      simp only [h2, h2', h3, h3', h4, h4', hr3, hr4, Fin.snoc_last, Fin.snoc_castSucc])

@[simp] lemma mkBiggerDomPred_pred {l : ℕ} (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    (ia ia' : Fin (kParam k_r k_x) → Fin l) (n : ℕ) (G : SimpleGraph (Fin n)) (xs : Fin l → Fin n) :
    (mkBiggerDomPred nbhd_p rel_p ia ia').pred n G xs =
      biggerDom nbhd_p rel_p G (xs ∘ ia) (xs ∘ ia') := rfl

/-- Full validity predicate: `validBase G a` and no `a'` has `validBase G a' ∧ biggerDom G a a'`. -/
def validTower (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin (kParam k_r k_x) → Fin n) : Prop :=
  validBase nbhd_p rel_p G a ∧
  ¬ ∃ a' : Fin (kParam k_r k_x) → Fin n,
      validBase nbhd_p rel_p G a' ∧ biggerDom nbhd_p rel_p G a a'

def validPred (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3)) :
    DefPred (kParam k_r k_x) :=
  let k := kParam k_r k_x
  let ia : Fin k → Fin (k + k) := fun i => Fin.castAdd k i
  let ia' : Fin k → Fin (k + k) := fun i => Fin.natAdd k i
  ((mkValidBasePred nbhd_p rel_p id).and
    (DefPred.exMany k ((mkValidBasePred nbhd_p rel_p ia').and
      (mkBiggerDomPred nbhd_p rel_p ia ia'))).not).ofEquiv
    (fun n G a => validTower nbhd_p rel_p G a)
    (by
      intro n G a
      dsimp only [DefPred.and, DefPred.not, validTower]
      rw [DefPred.exMany_pred]
      simp only [mkValidBasePred_pred, mkBiggerDomPred_pred]
      have h1 : (a ∘ id) = a := rfl
      have h2 : ∀ a' : Fin k → Fin n, (DefPred.appendVec a a' ∘ ia) = a := by
        intro a'; funext i; exact DefPred.appendVec_castAdd a a' i
      have h3 : ∀ a' : Fin k → Fin n, (DefPred.appendVec a a' ∘ ia') = a' := by
        intro a'; funext i; exact DefPred.appendVec_natAdd a a' i
      simp only [h1, h2, h3]
      rfl)

/-! ## Part 6: Deterministic Soundness, Completeness, and Exact Pinning (`|D_a| - 1 = T`) -/

/-- Soundness of `validBase`: for any `a` satisfying `validBase`, `∑_{i < |D_a|} tower i ≤ |N_X|`,
and in particular `tower (|D_a| - 1) ≤ |N_X|`. -/
lemma tower_le_card_of_validBase (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin (kParam k_r k_x) → Fin n)
    (hvb : validBase nbhd_p rel_p G a) :
    let D : Finset (Fin n) := Finset.univ.filter (fun z => inDom nbhd_p rel_p G a z)
    let NX : Finset (Fin n) := Finset.univ.filter (fun z => evalNbhd nbhd_p G (xOf a) z)
    D.Nonempty ∧ tower (D.card - 1) ≤ NX.card := by
  classical
  dsimp only
  set D : Finset (Fin n) := Finset.univ.filter (fun z => inDom nbhd_p rel_p G a z)
  set NX : Finset (Fin n) := Finset.univ.filter (fun z => evalNbhd nbhd_p G (xOf a) z)
  rcases hvb with ⟨_, _, ⟨x_ne, hx_ne⟩, hirr, htrans, htri, hdisj, hmin1, hstep⟩
  have hDne : D.Nonempty := ⟨x_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_ne⟩⟩
  refine ⟨hDne, ?_⟩
  let lt := ltRel nbhd_p rel_p G a
  obtain ⟨e, hmem, hsurj, hmono⟩ := Counter.exists_strictMono_enum lt D.card D rfl
    (fun x hx => hirr x (Finset.mem_filter.mp hx).2)
    (fun x hx y hy z hz => htrans x y z (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2)
    (fun x hx y hy => htri x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  let L : Fin D.card → Finset (Fin n) :=
    fun i => Finset.univ.filter (fun u => inLayer nbhd_p rel_p G a (e i) u)
  have hLcard : ∀ i : Fin D.card, (L i).card = tower i.val := by
    intro ⟨i, hi⟩
    induction i with
    | zero =>
      have he0 : inDom nbhd_p rel_p G a (e ⟨0, hi⟩) :=
        (Finset.mem_filter.mp (hmem ⟨0, hi⟩)).2
      have hisMin : ∀ z, inDom nbhd_p rel_p G a z → ¬ lt z (e ⟨0, hi⟩) := by
        intro z hz hlt
        obtain ⟨j, rfl⟩ := hsurj z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
        rcases lt_trichotomy j.val 0 with h | h | h
        · omega
        · have hj : j = ⟨0, hi⟩ := Fin.ext h
          rw [hj] at hlt
          exact hirr _ he0 hlt
        · exact hirr _ he0 (htrans _ _ _ he0 (Finset.mem_filter.mp (hmem j)).2 he0
            (hmono ⟨0, hi⟩ j h) hlt)
      obtain ⟨u0, hu0, huniq⟩ := hmin1 (e ⟨0, hi⟩) he0 hisMin
      have hEq : L ⟨0, hi⟩ = {u0} := by
        ext u
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨huniq u, fun h => h ▸ hu0⟩
      rw [hEq, Finset.card_singleton, tower]
    | succ i ih =>
      have hi0 : i < D.card := Nat.lt_of_succ_lt hi
      have hei : inDom nbhd_p rel_p G a (e ⟨i, hi0⟩) :=
        (Finset.mem_filter.mp (hmem ⟨i, hi0⟩)).2
      have hei1 : inDom nbhd_p rel_p G a (e ⟨i + 1, hi⟩) :=
        (Finset.mem_filter.mp (hmem ⟨i + 1, hi⟩)).2
      have hlt_step : lt (e ⟨i, hi0⟩) (e ⟨i + 1, hi⟩) :=
        hmono ⟨i, hi0⟩ ⟨i + 1, hi⟩ (Nat.lt_succ_self i)
      have hconsec : ∀ z, inDom nbhd_p rel_p G a z →
          ¬ (lt (e ⟨i, hi0⟩) z ∧ lt z (e ⟨i + 1, hi⟩)) := by
        intro z hz ⟨h1, h2⟩
        obtain ⟨j, rfl⟩ := hsurj z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
        have hj1 : i < j.val := by
          by_contra hle
          rcases lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt' | heq'
          · exact hirr _ hei (htrans _ _ _ hei hz hei h1 (hmono j ⟨i, hi0⟩ hlt'))
          · have hj : j = ⟨i, hi0⟩ := Fin.ext heq'
            rw [hj] at h1
            exact hirr _ hei h1
        have hj2 : j.val < i + 1 := by
          by_contra hle
          rcases lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt' | heq'
          · exact hirr _ hei1 (htrans _ _ _ hei1 hz hei1 (hmono ⟨i + 1, hi⟩ j hlt') h2)
          · have hj : j = ⟨i + 1, hi⟩ := Fin.ext heq'.symm
            rw [hj] at h2
            exact hirr _ hei1 h2
        omega
      obtain ⟨hempty, hadd, hext⟩ := hstep (e ⟨i, hi0⟩) (e ⟨i + 1, hi⟩) hei hei1 hlt_step hconsec
      have hpow := card_eq_two_pow_of_powerset_bij (L ⟨i, hi0⟩) (L ⟨i + 1, hi⟩)
        (fun b u => evalRel rel_p G (rOf a) (wMemOf a) b u)
        (by
          obtain ⟨b0, hb0, h0⟩ := hempty
          exact ⟨b0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0⟩,
            fun u hu => h0 u (Finset.mem_filter.mp hu).2⟩)
        (by
          intro b hb u hu
          obtain ⟨b', hb', hspec⟩ := hadd b u (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hu).2
          exact ⟨b', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩,
            fun w hw => hspec w (Finset.mem_filter.mp hw).2⟩)
        (by
          intro b1 hb1 b2 hb2 hiff
          exact hext b1 b2 (Finset.mem_filter.mp hb1).2 (Finset.mem_filter.mp hb2).2
            (fun u hu => hiff u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)))
      rw [hpow, ih hi0, tower]
  have hlast_sub : L ⟨D.card - 1, Nat.sub_lt hDne.card_pos Nat.one_pos⟩ ⊆ NX := by
    intro u hu
    have hlay := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlay.1.1⟩
  calc tower (D.card - 1)
      = (L ⟨D.card - 1, Nat.sub_lt hDne.card_pos Nat.one_pos⟩).card :=
        (hLcard ⟨D.card - 1, Nat.sub_lt hDne.card_pos Nat.one_pos⟩).symm
    _ ≤ NX.card := Finset.card_le_card hlast_sub

/-- Soundness of `biggerDom`: if `biggerDom G a a'`, then `|D_a| < |D_{a'}|`. -/
lemma card_lt_of_biggerDom (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    {n : ℕ} (G : SimpleGraph (Fin n)) (a a' : Fin (kParam k_r k_x) → Fin n)
    (hbig : biggerDom nbhd_p rel_p G a a') :
    (Finset.univ.filter (fun z => inDom nbhd_p rel_p G a z)).card <
    (Finset.univ.filter (fun z => inDom nbhd_p rel_p G a' z)).card := by
  classical
  set A := Finset.univ.filter (fun z => inDom nbhd_p rel_p G a z)
  set B := Finset.univ.filter (fun z => inDom nbhd_p rel_p G a' z)
  obtain ⟨r_cmp, v, h1, h2, h3⟩ := hbig
  refine card_lt_of_bigger A B (fun x y => evalRel rel_p G r_cmp v x y) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨y, hyB, hynA, hxy, huniq⟩ := h1 x (Finset.mem_filter.mp hx.1).2
      (fun h => hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    refine ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB⟩,
      fun h => hynA (Finset.mem_filter.mp h).2⟩, hxy, ?_⟩
    intro y' hy' hxy'
    rw [Finset.mem_sdiff] at hy'
    exact huniq y' (Finset.mem_filter.mp hy'.1).2
      (fun h => hy'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) hxy'
  · intro y hy x1 hx1 x2 hx2 h1y h2y
    rw [Finset.mem_sdiff] at hy hx1 hx2
    exact h2 y x1 x2 (Finset.mem_filter.mp hy.1).2
      (fun h => hy.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      (Finset.mem_filter.mp hx1.1).2
      (fun h => hx1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      (Finset.mem_filter.mp hx2.1).2
      (fun h => hx2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) h1y h2y
  · obtain ⟨y0, hy0B, hy0nA, hno⟩ := h3
    refine ⟨y0, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0B⟩,
      fun h => hy0nA (Finset.mem_filter.mp h).2⟩, ?_⟩
    intro x hx
    rw [Finset.mem_sdiff] at hx
    exact hno x (Finset.mem_filter.mp hx.1).2
      (fun h => hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

/-- Main deterministic pinning theorem shared by both `H1` and `H2`.
Given `nbhd_p` and `rel_p`, under `UPPER`, `SIZE`, and `UnivPairs`, the four formulas
`(valid_φ, dom_φ, lt_φ, mem_φ)` satisfy:
1. There exists a valid parameter `a` with `UNIV` for `mem_φ` and `|D_a| - 1 = T`.
2. Every valid parameter `a` has `|D_a| - 1 = T`. -/
theorem logic_tower_main (nbhd_p : DefPred (k_x + 1)) (rel_p : DefPred (k_r + 3))
    {n T K_max : ℕ} (G : SimpleGraph (Fin n))
    (hUpper : ∀ X : Fin k_x → Fin n,
      (Finset.univ.filter (fun z => evalNbhd nbhd_p G X z)).card ≤ K_max)
    (hKmax_lt : K_max < tower (T + 1))
    (hSize : ∃ X : Fin k_x → Fin n,
      (T + 1) + (∑ i ∈ Finset.range (T + 1), tower i) + k_r ≤
        (Finset.univ.filter (fun z => evalNbhd nbhd_p G X z)).card)
    (hN_big : K_max + k_r + 1 ≤ n ∧ 2 * (T + 1) + k_r ≤ n)
    (hUniv : UnivPairs (evalRel rel_p G)
      (max ((T + 1) * K_max) (max (2 * (tower T) ^ 2) ((T + 1) ^ 2)))) :
    let valid_φ := (validPred (k_r := k_r) (k_x := k_x) nbhd_p rel_p).toFormula
    let dom_φ := (domPred (k_r := k_r) (k_x := k_x) nbhd_p rel_p).toFormula
    let lt_φ := (ltPred (k_r := k_r) (k_x := k_x) nbhd_p rel_p).toFormula
    let mem_φ := (memPred (k_r := k_r) (k_x := k_x) rel_p).toFormula
    let ok (a : Fin (kParam k_r k_x) → Fin n) (D : Finset (Fin n)) : Prop :=
      let lt (x y : Fin n) :=
        @Language.Formula.Realize _ _ G.structure _ lt_φ (Fin.snoc (Fin.snoc a x) y)
      @Language.Formula.Realize _ _ G.structure _ valid_φ a ∧
      (∀ x, x ∈ D ↔ @Language.Formula.Realize _ _ G.structure _ dom_φ (Fin.snoc a x)) ∧
      D.Nonempty ∧
      (∀ x ∈ D, ¬ lt x x) ∧
      (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, lt x y → lt y z → lt x z) ∧
      (∀ x ∈ D, ∀ y ∈ D, lt x y ∨ x = y ∨ lt y x)
    (∃ a D, ok a D ∧
      (∀ U ⊆ D, ∃ v, ∀ x ∈ D,
        @Language.Formula.Realize _ _ G.structure _ mem_φ (Fin.snoc (Fin.snoc a v) x) ↔ x ∈ U) ∧
      D.card - 1 = T) ∧
    (∀ a D, ok a D → D.card - 1 = T) := by
  classical
  set M := max ((T + 1) * K_max) (max (2 * (tower T) ^ 2) ((T + 1) ^ 2))
  -- Helper: realize equivalences for the 4 formulas
  have hreal_valid : ∀ a,
      @Language.Formula.Realize _ _ G.structure _ (validPred nbhd_p rel_p).toFormula a ↔
      validTower nbhd_p rel_p G a := by
    intro a
    rw [(validPred nbhd_p rel_p).realize_toFormula n G a]
    rfl
  have hreal_dom : ∀ a x,
      @Language.Formula.Realize _ _ G.structure _ (domPred nbhd_p rel_p).toFormula (Fin.snoc a x) ↔
      inDom nbhd_p rel_p G a x := by
    intro a x
    rw [(domPred nbhd_p rel_p).realize_toFormula n G (Fin.snoc a x)]
    simp only [domPred, DefPred.ofEquiv_pred, Fin.init_snoc, Fin.snoc_last]
  have hreal_lt : ∀ a x y,
      @Language.Formula.Realize _ _ G.structure _ (ltPred nbhd_p rel_p).toFormula
        (Fin.snoc (Fin.snoc a x) y) ↔
      ltRel nbhd_p rel_p G a x y := by
    intro a x y
    rw [(ltPred nbhd_p rel_p).realize_toFormula n G (Fin.snoc (Fin.snoc a x) y)]
    simp only [ltPred, DefPred.ofEquiv_pred, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]
  have hreal_mem : ∀ a v x,
      @Language.Formula.Realize _ _ G.structure _ (memPred (k_r := k_r) (k_x := k_x) rel_p).toFormula
        (Fin.snoc (Fin.snoc a v) x) ↔
      evalRel rel_p G (rOf a) v (x0Of a) x := by
    intro a v x
    rw [(memPred (k_r := k_r) (k_x := k_x) rel_p).realize_toFormula n G (Fin.snoc (Fin.snoc a v) x)]
    simp only [memPred, DefPred.ofEquiv_pred, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]
  -- Upper bound for EVERY validBase parameter a: |D_a| ≤ T + 1
  have hcard_le : ∀ a, validBase nbhd_p rel_p G a →
      (Finset.univ.filter (fun z => inDom nbhd_p rel_p G a z)).card ≤ T + 1 := by
    intro a hvb
    obtain ⟨hDne, htow⟩ := tower_le_card_of_validBase nbhd_p rel_p G a hvb
    have hlt : tower ((Finset.univ.filter (fun z => inDom nbhd_p rel_p G a z)).card - 1) <
        tower (T + 1) :=
      lt_of_le_of_lt (htow.trans (hUpper (xOf a))) hKmax_lt
    have hsub : (Finset.univ.filter (fun z => inDom nbhd_p rel_p G a z)).card - 1 < T + 1 := by
      by_contra hge
      exact not_lt_of_ge (tower_strictMono.monotone (Nat.le_of_not_lt hge)) hlt
    have hpos : 1 ≤ (Finset.univ.filter (fun z => inDom nbhd_p rel_p G a z)).card := hDne.card_pos
    omega
  -- Step 1: Construct a witness a* with validBase a* and |D_{a*}| = T + 1
  obtain ⟨Xstar, hXstar⟩ := hSize
  set NXstar := Finset.univ.filter (fun z => evalNbhd nbhd_p G Xstar z)
  have hkr_le_n : k_r ≤ n := by omega
  let rstar : Fin k_r → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkr_le_n⟩
  have hrstar_inj : Function.Injective rstar := fun i j h =>
    Fin.ext (by simpa [rstar] using congrArg Fin.val h)
  set Rstar : Finset (Fin n) := Finset.univ.image rstar
  set Astar : Finset (Fin n) := NXstar \ Rstar
  have hAstar_mem : ∀ z, z ∈ Astar ↔ inA nbhd_p G rstar Xstar z := by
    intro z
    simp only [Astar, NXstar, Rstar, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image, not_exists, inA]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun i hi => h2 i hi.symm⟩,
      fun ⟨h1, h2⟩ => ⟨h1, fun i hi => h2 i hi.symm⟩⟩
  have hAstar_card_ge : (T + 1) + ∑ i ∈ Finset.range (T + 1), tower i ≤ Astar.card := by
    have hR : Rstar.card ≤ k_r := (Finset.card_image_le).trans (by simp)
    have hsdiff : NXstar.card - Rstar.card ≤ Astar.card := Finset.le_card_sdiff Rstar NXstar
    omega
  have hAstar_card_le : Astar.card ≤ K_max :=
    (Finset.card_le_card Finset.sdiff_subset).trans (hUpper Xstar)
  -- Pick x0 ∉ Astar ∪ Rstar
  have hx0_exists : ∃ x0 : Fin n, x0 ∉ Astar ∧ x0 ∉ Rstar := by
    have hUcard : (Astar ∪ Rstar).card < Fintype.card (Fin n) := by
      have hR : Rstar.card ≤ k_r := (Finset.card_image_le).trans (by simp)
      calc (Astar ∪ Rstar).card ≤ Astar.card + Rstar.card := Finset.card_union_le _ _
        _ ≤ K_max + k_r := Nat.add_le_add hAstar_card_le hR
        _ < n := by omega
        _ = Fintype.card (Fin n) := by simp
    obtain ⟨x0, _, hx0⟩ := Finset.exists_mem_notMem_of_card_lt_card hUcard
    exact ⟨x0, fun h => hx0 (Finset.mem_union_left _ h), fun h => hx0 (Finset.mem_union_right _ h)⟩
  obtain ⟨x0star, hx0_notA, hx0_notR⟩ := hx0_exists
  -- Partition Astar into Dstar (size T + 1) and Lstar (size tower i)
  obtain ⟨Dstar, Lstar, hDstar_sub, hDstar_card, hLstar_sub, hLstar_card, hLstar_disj⟩ :=
    exists_disjoint_tower_partition Astar (T + 1) hAstar_card_ge
  -- (a) Choose d0star via UnivPairs so D = Dstar
  have hd0_exists : ∃ d0 : Fin n, ∀ z ∈ Astar, evalRel rel_p G rstar d0 x0star z ↔ z ∈ Dstar := by
    let F : Finset (Sym2 (Fin n)) := Astar.image (fun z => s(x0star, z))
    have hFcard : F.card ≤ M := by
      calc F.card ≤ Astar.card := Finset.card_image_le
        _ ≤ K_max := hAstar_card_le
        _ ≤ (T + 1) * K_max := Nat.le_mul_of_pos_left _ (Nat.succ_pos T)
        _ ≤ M := le_max_left _ _
    have hFdiag : ∀ e ∈ F, ¬ e.IsDiag := by
      intro e he
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
      rw [Sym2.mk_isDiag_iff]
      exact fun h => hx0_notA (h ▸ hz)
    have hFr : ∀ e ∈ F, ∀ i, rstar i ∉ e := by
      intro e he i hmem
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
      rw [Sym2.mem_iff] at hmem
      rcases hmem with h | h
      · exact hx0_notR (h ▸ Finset.mem_image_of_mem rstar (Finset.mem_univ i))
      · exact (hAstar_mem z).mp hz |>.2 i h.symm
    let f : Sym2 (Fin n) → Bool := fun e =>
      decide (∃ z ∈ Dstar, s(x0star, z) = e)
    obtain ⟨d0, hd0⟩ := hUniv rstar hrstar_inj F hFcard hFdiag hFr f
    refine ⟨d0, fun z hz => ?_⟩
    rw [hd0 x0star z (Finset.mem_image_of_mem _ hz)]
    simp only [f, decide_eq_true_eq]
    constructor
    · rintro ⟨z', hz', heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hz'
      · exact absurd (h1 ▸ hz) hx0_notA
    · intro hzD
      exact ⟨z, hzD, rfl⟩
  obtain ⟨d0star, hd0star⟩ := hd0_exists
  -- (b) Choose vOrdstar, sOrdstar via exists_threshold_linord Dstar + UnivPairs
  obtain ⟨Hord, Uord, hHsymm, hHirr, hUsub, hlt_irr, hlt_trans, hlt_tri⟩ :=
    exists_threshold_linord Dstar
  have hvOrd_exists : ∃ vOrd : Fin n, ∀ x ∈ Dstar, ∀ y ∈ Dstar, x ≠ y →
      (evalRel rel_p G rstar vOrd x y ↔ Hord x y) := by
    let F : Finset (Sym2 (Fin n)) :=
      (Dstar ×ˢ Dstar).filter (fun p => p.1 ≠ p.2) |>.image (fun p => s(p.1, p.2))
    have hFcard : F.card ≤ M := by
      calc F.card ≤ ((Dstar ×ˢ Dstar).filter (fun p => p.1 ≠ p.2)).card := Finset.card_image_le
        _ ≤ (Dstar ×ˢ Dstar).card := Finset.card_filter_le _ _
        _ = (T + 1) ^ 2 := by rw [Finset.card_product, hDstar_card, sq]
        _ ≤ max (2 * (tower T) ^ 2) ((T + 1) ^ 2) := le_max_right _ _
        _ ≤ M := le_max_right _ _
    have hFdiag : ∀ e ∈ F, ¬ e.IsDiag := by
      intro e he
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
      rw [Sym2.mk_isDiag_iff]
      exact (Finset.mem_filter.mp hxy).2
    have hFr : ∀ e ∈ F, ∀ i, rstar i ∉ e := by
      intro e he i hmem
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
      have hxA : x ∈ Astar := hDstar_sub (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1
      have hyA : y ∈ Astar := hDstar_sub (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).2
      rw [Sym2.mem_iff] at hmem
      rcases hmem with h | h
      · exact ((hAstar_mem x).mp hxA).2 i h.symm
      · exact ((hAstar_mem y).mp hyA).2 i h.symm
    let f : Sym2 (Fin n) → Bool := fun e =>
      decide (∃ x ∈ Dstar, ∃ y ∈ Dstar, s(x, y) = e ∧ Hord x y)
    obtain ⟨vOrd, hvOrd⟩ := hUniv rstar hrstar_inj F hFcard hFdiag hFr f
    refine ⟨vOrd, fun x hx y hy hne => ?_⟩
    have hmemF : s(x, y) ∈ F :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩, rfl⟩
    rw [hvOrd x y hmemF]
    simp only [f, decide_eq_true_eq]
    constructor
    · rintro ⟨x', _, y', _, heq, hH⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hH
      · exact hHsymm _ _ hH
    · intro hH
      exact ⟨x, hx, y, hy, rfl, hH⟩
  obtain ⟨vOrdstar, hvOrdstar⟩ := hvOrd_exists
  have hsOrd_exists : ∃ sOrd : Fin n, ∀ x ∈ Dstar,
      (evalRel rel_p G rstar sOrd x0star x ↔ x ∈ Uord) := by
    let F : Finset (Sym2 (Fin n)) := Dstar.image (fun x => s(x0star, x))
    have hFcard : F.card ≤ M := by
      calc F.card ≤ Dstar.card := Finset.card_image_le
        _ = T + 1 := hDstar_card
        _ ≤ (T + 1) ^ 2 := by nlinarith
        _ ≤ max (2 * (tower T) ^ 2) ((T + 1) ^ 2) := le_max_right _ _
        _ ≤ M := le_max_right _ _
    have hFdiag : ∀ e ∈ F, ¬ e.IsDiag := by
      intro e he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
      rw [Sym2.mk_isDiag_iff]
      exact fun h => hx0_notA (h ▸ hDstar_sub hx)
    have hFr : ∀ e ∈ F, ∀ i, rstar i ∉ e := by
      intro e he i hmem
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
      rw [Sym2.mem_iff] at hmem
      rcases hmem with h | h
      · exact hx0_notR (h ▸ Finset.mem_image_of_mem rstar (Finset.mem_univ i))
      · exact ((hAstar_mem x).mp (hDstar_sub hx)).2 i h.symm
    let f : Sym2 (Fin n) → Bool := fun e => decide (∃ x ∈ Uord, s(x0star, x) = e)
    obtain ⟨sOrd, hsOrd⟩ := hUniv rstar hrstar_inj F hFcard hFdiag hFr f
    refine ⟨sOrd, fun x hx => ?_⟩
    rw [hsOrd x0star x (Finset.mem_image_of_mem _ hx)]
    simp only [f, decide_eq_true_eq]
    constructor
    · rintro ⟨x', hx', heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hx'
      · exact absurd (h1 ▸ hDstar_sub hx) hx0_notA
    · intro hxU
      exact ⟨x, hxU, rfl⟩
  obtain ⟨sOrdstar, hsOrdstar⟩ := hsOrd_exists
  -- Enumerate Dstar in the strict linear order defined by (Hord, Uord)
  let inNStar0 (x z : Fin n) : Prop := (x ∈ Uord ∧ z = x) ∨ (z ≠ x ∧ Hord x z)
  let lt0 (x y : Fin n) : Prop :=
    (∀ z ∈ Dstar, inNStar0 x z → inNStar0 y z) ∧
    (∃ z ∈ Dstar, inNStar0 y z ∧ ¬ inNStar0 x z)
  obtain ⟨eD, heD_mem, heD_surj, heD_mono⟩ :=
    Counter.exists_strictMono_enum lt0 Dstar.card Dstar rfl hlt_irr hlt_trans hlt_tri
  have heD_inj : Function.Injective eD := by
    intro i j h
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd (h ▸ heD_mono i j hij) (hlt_irr _ (heD_mem j))
    · rfl
    · exact absurd (h ▸ heD_mono j i hji) (hlt_irr _ (heD_mem j))
  let idxOfD : Fin Dstar.card → Fin (T + 1) := fun i => Fin.cast hDstar_card i
  -- (c) Choose wTowstar so L(eD i) = Lstar (idxOfD i) inside Mstar = Astar \ Dstar
  set Mstar := Astar \ Dstar
  have hwTow_exists : ∃ wTow : Fin n, ∀ i : Fin Dstar.card, ∀ u ∈ Mstar,
      (evalRel rel_p G rstar wTow (eD i) u ↔ u ∈ Lstar (idxOfD i)) := by
    let F : Finset (Sym2 (Fin n)) := (Dstar ×ˢ Mstar).image (fun p => s(p.1, p.2))
    have hFcard : F.card ≤ M := by
      calc F.card ≤ (Dstar ×ˢ Mstar).card := Finset.card_image_le
        _ = Dstar.card * Mstar.card := Finset.card_product _ _
        _ ≤ (T + 1) * K_max := by
          rw [hDstar_card]
          exact Nat.mul_le_mul_left _ ((Finset.card_le_card Finset.sdiff_subset).trans hAstar_card_le)
        _ ≤ M := le_max_left _ _
    have hFdiag : ∀ e ∈ F, ¬ e.IsDiag := by
      intro e he
      obtain ⟨⟨x, u⟩, hxu, rfl⟩ := Finset.mem_image.mp he
      rw [Sym2.mk_isDiag_iff]
      have hxD := (Finset.mem_product.mp hxu).1
      have huM := (Finset.mem_product.mp hxu).2
      exact fun h => (Finset.mem_sdiff.mp huM).2 (h ▸ hxD)
    have hFr : ∀ e ∈ F, ∀ i, rstar i ∉ e := by
      intro e he i hmem
      obtain ⟨⟨x, u⟩, hxu, rfl⟩ := Finset.mem_image.mp he
      have hxA := hDstar_sub (Finset.mem_product.mp hxu).1
      have huA := (Finset.mem_sdiff.mp (Finset.mem_product.mp hxu).2).1
      rw [Sym2.mem_iff] at hmem
      rcases hmem with h | h
      · exact ((hAstar_mem x).mp hxA).2 i h.symm
      · exact ((hAstar_mem u).mp huA).2 i h.symm
    let f : Sym2 (Fin n) → Bool := fun e =>
      decide (∃ i : Fin Dstar.card, ∃ u ∈ Lstar (idxOfD i), s(eD i, u) = e)
    obtain ⟨wTow, hwTow⟩ := hUniv rstar hrstar_inj F hFcard hFdiag hFr f
    refine ⟨wTow, fun i u hu => ?_⟩
    have hmemF : s(eD i, u) ∈ F :=
      Finset.mem_image.mpr ⟨(eD i, u), Finset.mem_product.mpr ⟨heD_mem i, hu⟩, rfl⟩
    rw [hwTow (eD i) u hmemF]
    simp only [f, decide_eq_true_eq]
    constructor
    · rintro ⟨j, u', hu', heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨heij, rfl⟩ | ⟨_, h2⟩
      · have hij : j = i := heD_inj heij
        exact hij ▸ hu'
      · have hu'M : u' ∈ Mstar := hLstar_sub (idxOfD j) hu'
        exact absurd (h2 ▸ heD_mem i) (Finset.mem_sdiff.mp hu'M).2
    · intro huL
      exact ⟨i, u, huL, rfl⟩
  obtain ⟨wTowstar, hwTowstar⟩ := hwTow_exists
  -- (d) Choose wMemstar coding powerset bijections Lstar (i+1) ↔ Powerset(Lstar i) for all i < T
  have hMstep : ∀ i : Fin T, ∃ M_i : Fin n → Fin n → Prop,
      (∃ b0 ∈ Lstar i.succ, ∀ u ∈ Lstar i.castSucc, ¬ M_i b0 u) ∧
      (∀ b ∈ Lstar i.succ, ∀ u ∈ Lstar i.castSucc,
        ∃ b' ∈ Lstar i.succ, ∀ w ∈ Lstar i.castSucc, M_i b' w ↔ (M_i b w ∨ w = u)) ∧
      (∀ b1 ∈ Lstar i.succ, ∀ b2 ∈ Lstar i.succ,
        (∀ u ∈ Lstar i.castSucc, M_i b1 u ↔ M_i b2 u) → b1 = b2) := by
    intro i
    refine exists_powerset_bij_rel (Lstar i.castSucc) (Lstar i.succ) ?_
    rw [hLstar_card i.succ, hLstar_card i.castSucc]
    simp [tower]
  choose Mstep hMstep_empty hMstep_add hMstep_ext using hMstep
  have hwMem_exists : ∃ wMem : Fin n, ∀ i : Fin T, ∀ b ∈ Lstar i.succ, ∀ u ∈ Lstar i.castSucc,
      (evalRel rel_p G rstar wMem b u ↔ Mstep i b u) := by
    let Fi : Fin T → Finset (Sym2 (Fin n)) := fun i =>
      (Lstar i.succ ×ˢ Lstar i.castSucc).image (fun p => s(p.1, p.2))
    let F : Finset (Sym2 (Fin n)) := Finset.univ.biUnion Fi
    have hFcard : F.card ≤ M := by
      have hsum : ∑ i : Fin T, (Fi i).card ≤ 2 * (tower T) ^ 2 := by
        calc ∑ i : Fin T, (Fi i).card
            ≤ ∑ i : Fin T, (Lstar i.succ).card * (Lstar i.castSucc).card := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact Finset.card_image_le.trans (by rw [Finset.card_product])
          _ = ∑ i : Fin T, tower (i.val + 1) * tower i.val := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hLstar_card i.succ, hLstar_card i.castSucc]; rfl
          _ ≤ ∑ i : Fin T, tower T * tower i.val := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact Nat.mul_le_mul_right _ (tower_strictMono.monotone (Nat.succ_le_of_lt i.isLt))
          _ = tower T * ∑ i : Fin T, tower i.val := (Finset.mul_sum _ _ _).symm
          _ = tower T * ∑ i ∈ Finset.range T, tower i := by
              congr 1; exact Fin.sum_univ_eq_sum_range tower T
          _ ≤ tower T * (2 * tower T) := by
              refine Nat.mul_le_mul_left _ ?_
              have h1 := sum_tower_le T
              have h2 : tower T ≤ tower T := le_rfl
              omega
          _ = 2 * (tower T) ^ 2 := by ring
      calc F.card ≤ ∑ i : Fin T, (Fi i).card := Finset.card_biUnion_le
        _ ≤ 2 * (tower T) ^ 2 := hsum
        _ ≤ max (2 * (tower T) ^ 2) ((T + 1) ^ 2) := le_max_left _ _
        _ ≤ M := le_max_right _ _
    have hFdiag : ∀ e ∈ F, ¬ e.IsDiag := by
      intro e he
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      obtain ⟨⟨b, u⟩, hbu, rfl⟩ := Finset.mem_image.mp hi
      rw [Sym2.mk_isDiag_iff]
      intro hEq
      have hdisj := hLstar_disj i.succ i.castSucc (by
        intro h; have := congrArg Fin.val h; simp at this)
      exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hbu).1
        (hEq ▸ (Finset.mem_product.mp hbu).2)
    have hFr : ∀ e ∈ F, ∀ k, rstar k ∉ e := by
      intro e he k hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      obtain ⟨⟨b, u⟩, hbu, rfl⟩ := Finset.mem_image.mp hi
      have hbA := (Finset.mem_sdiff.mp (hLstar_sub i.succ (Finset.mem_product.mp hbu).1)).1
      have huA := (Finset.mem_sdiff.mp (hLstar_sub i.castSucc (Finset.mem_product.mp hbu).2)).1
      rw [Sym2.mem_iff] at hmem
      rcases hmem with h | h
      · exact ((hAstar_mem b).mp hbA).2 k h.symm
      · exact ((hAstar_mem u).mp huA).2 k h.symm
    let f : Sym2 (Fin n) → Bool := fun e =>
      decide (∃ i : Fin T, ∃ b ∈ Lstar i.succ, ∃ u ∈ Lstar i.castSucc,
        s(b, u) = e ∧ Mstep i b u)
    obtain ⟨wMem, hwMem⟩ := hUniv rstar hrstar_inj F hFcard hFdiag hFr f
    refine ⟨wMem, fun i b hb u hu => ?_⟩
    have hmemF : s(b, u) ∈ F := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨(b, u), Finset.mem_product.mpr ⟨hb, hu⟩, rfl⟩⟩
    rw [hwMem b u hmemF]
    simp only [f, decide_eq_true_eq]
    constructor
    · rintro ⟨j, b', hb', u', hu', heq, hM⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hij : j = i := by
          by_contra hne
          have hne' : j.succ ≠ i.succ := fun h => hne (Fin.succ_injective _ h)
          exact Finset.disjoint_left.mp (hLstar_disj j.succ i.succ hne') hb' hb
        exact hij ▸ hM
      · have hne1 : j.succ ≠ i.castSucc := by
          intro h
          have hne2 : j.castSucc ≠ i.succ := by
            intro h2
            have hv1 := congrArg Fin.val h
            have hv2 := congrArg Fin.val h2
            simp at hv1 hv2; omega
          exact Finset.disjoint_left.mp (hLstar_disj j.castSucc i.succ hne2) hu' hb
        exact absurd hu (Finset.disjoint_left.mp (hLstar_disj j.succ i.castSucc hne1) hb')
    · intro hM
      exact ⟨i, b, hb, u, hu, rfl, hM⟩
  obtain ⟨wMemstar, hwMemstar⟩ := hwMem_exists
  -- Assemble astar and prove validBase astar + |D_{astar}| = T + 1
  let astar : Fin (kParam k_r k_x) → Fin n :=
    packParam rstar Xstar x0star d0star vOrdstar sOrdstar wTowstar wMemstar
  have hdom_astar : ∀ z, inDom nbhd_p rel_p G astar z ↔ z ∈ Dstar := by
    intro z
    simp only [inDom, astar, rOf_packParam, xOf_packParam, d0Of_packParam, x0Of_packParam]
    rw [← hAstar_mem]
    constructor
    · rintro ⟨hzA, hrel⟩
      exact (hd0star z hzA).mp hrel
    · intro hzD
      exact ⟨hDstar_sub hzD, (hd0star z (hDstar_sub hzD)).mpr hzD⟩
  have hD_eq_Dstar : Finset.univ.filter (fun z => inDom nbhd_p rel_p G astar z) = Dstar := by
    ext z; simp [hdom_astar]
  have hNStar_astar : ∀ x ∈ Dstar, ∀ z ∈ Dstar,
      inNStar rel_p G astar x z ↔ inNStar0 x z := by
    intro x hx z hz
    simp only [inNStar, inNStar0, astar, rOf_packParam, sOrdOf_packParam, x0Of_packParam,
      vOrdOf_packParam]
    constructor
    · rintro (⟨h1, rfl⟩ | ⟨hne, h2⟩)
      · exact Or.inl ⟨(hsOrdstar z hz).mp h1, rfl⟩
      · exact Or.inr ⟨hne, (hvOrdstar x hx z hz (Ne.symm hne)).mp h2⟩
    · rintro (⟨h1, rfl⟩ | ⟨hne, h2⟩)
      · exact Or.inl ⟨(hsOrdstar z hz).mpr h1, rfl⟩
      · exact Or.inr ⟨hne, (hvOrdstar x hx z hz (Ne.symm hne)).mpr h2⟩
  have hlt_astar : ∀ x ∈ Dstar, ∀ y ∈ Dstar,
      ltRel nbhd_p rel_p G astar x y ↔ lt0 x y := by
    intro x hx y hy
    simp only [ltRel, lt0, hdom_astar]
    constructor
    · rintro ⟨h1, z, hz, hyz, hnxz⟩
      exact ⟨fun z' hz' h => (hNStar_astar y hy z' hz').mp (h1 z' hz' ((hNStar_astar x hx z' hz').mpr h)),
        z, hz, (hNStar_astar y hy z hz).mp hyz, fun h => hnxz ((hNStar_astar x hx z hz).mpr h)⟩
    · rintro ⟨h1, z, hz, hyz, hnxz⟩
      exact ⟨fun z' hz' h => (hNStar_astar y hy z' hz').mpr (h1 z' hz' ((hNStar_astar x hx z' hz').mp h)),
        z, hz, (hNStar_astar y hy z hz).mpr hyz, fun h => hnxz ((hNStar_astar x hx z hz).mp h)⟩
  have hlay_astar : ∀ i : Fin Dstar.card, ∀ u,
      inLayer nbhd_p rel_p G astar (eD i) u ↔ u ∈ Lstar (idxOfD i) := by
    intro i u
    simp only [inLayer, astar, rOf_packParam, xOf_packParam, wTowOf_packParam]
    rw [← hAstar_mem, hdom_astar]
    constructor
    · rintro ⟨huA, hunD, hrel⟩
      exact (hwTowstar i u (Finset.mem_sdiff.mpr ⟨huA, hunD⟩)).mp hrel
    · intro huL
      have huM : u ∈ Mstar := hLstar_sub (idxOfD i) huL
      exact ⟨(Finset.mem_sdiff.mp huM).1, (Finset.mem_sdiff.mp huM).2,
        (hwTowstar i u huM).mpr huL⟩
  have hvb_astar : validBase nbhd_p rel_p G astar := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij hEq
      simp only [astar, rOf_packParam] at hEq
      exact hij (hrstar_inj hEq)
    · simp only [astar, rOf_packParam, xOf_packParam, x0Of_packParam]
      rw [← hAstar_mem]
      exact ⟨hx0_notA, fun i hEq => hx0_notR (hEq ▸ Finset.mem_image_of_mem rstar (Finset.mem_univ i))⟩
    · have hDne : Dstar.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hDne
      exact ⟨x, (hdom_astar x).mpr hx⟩
    · intro x hx
      rw [hdom_astar] at hx
      rw [hlt_astar x hx x hx]
      exact hlt_irr x hx
    · intro x y z hx hy hz h1 h2
      rw [hdom_astar] at hx hy hz
      rw [hlt_astar x hx y hy] at h1
      rw [hlt_astar y hy z hz] at h2
      rw [hlt_astar x hx z hz]
      exact hlt_trans x hx y hy z hz h1 h2
    · intro x y hx hy
      rw [hdom_astar] at hx hy
      rw [hlt_astar x hx y hy, hlt_astar y hy x hx]
      exact hlt_tri x hx y hy
    · intro x y u hx hy hne hux huy
      rw [hdom_astar] at hx hy
      obtain ⟨i, rfl⟩ := heD_surj x hx
      obtain ⟨j, rfl⟩ := heD_surj y hy
      rw [hlay_astar] at hux huy
      have hij : idxOfD i ≠ idxOfD j := fun h => hne (by
        have : i = j := Fin.cast_injective hDstar_card h
        rw [this])
      exact Finset.disjoint_left.mp (hLstar_disj (idxOfD i) (idxOfD j) hij) hux huy
    · intro x hx hmin
      rw [hdom_astar] at hx
      obtain ⟨i, rfl⟩ := heD_surj x hx
      have hi0 : i.val = 0 := by
        by_contra hne
        have hpos : 0 < i.val := Nat.pos_of_ne_zero hne
        have hlt_0i : lt0 (eD ⟨0, Nat.lt_trans hpos i.isLt⟩) (eD i) :=
          heD_mono ⟨0, Nat.lt_trans hpos i.isLt⟩ i hpos
        exact hmin (eD ⟨0, Nat.lt_trans hpos i.isLt⟩)
          ((hdom_astar _).mpr (heD_mem _))
          ((hlt_astar _ (heD_mem _) _ hx).mpr hlt_0i)
      have hcard1 : (Lstar (idxOfD i)).card = 1 := by
        rw [hLstar_card]; simp [idxOfD, hi0, tower]
      obtain ⟨u0, hu0eq⟩ := Finset.card_eq_one.mp hcard1
      refine ⟨u0, (hlay_astar i u0).mpr (by rw [hu0eq]; simp), fun u' hu' => ?_⟩
      have := (hlay_astar i u').mp hu'
      rw [hu0eq, Finset.mem_singleton] at this
      exact this
    · intro x y hx hy hxy hconsec
      rw [hdom_astar] at hx hy
      rw [hlt_astar x hx y hy] at hxy
      obtain ⟨i, rfl⟩ := heD_surj x hx
      obtain ⟨j, rfl⟩ := heD_surj y hy
      have hij : i.val < j.val := by
        by_contra hge
        rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hji | hjeq
        · exact hlt_irr _ hx (hlt_trans _ hx _ hy _ hx hxy (heD_mono j i hji))
        · have : i = j := Fin.ext hjeq.symm
          rw [this] at hxy; exact hlt_irr _ hy hxy
      have hj_eq : j.val = i.val + 1 := by
        by_contra hne
        have hmid : i.val + 1 < j.val := by omega
        let m : Fin Dstar.card := ⟨i.val + 1, lt_trans hmid j.isLt⟩
        have h1 : ltRel nbhd_p rel_p G astar (eD i) (eD m) :=
          (hlt_astar _ hx _ (heD_mem m)).mpr (heD_mono i m (Nat.lt_succ_self i.val))
        have h2 : ltRel nbhd_p rel_p G astar (eD m) (eD j) :=
          (hlt_astar _ (heD_mem m) _ hy).mpr (heD_mono m j hmid)
        exact hconsec (eD m) ((hdom_astar _).mpr (heD_mem m)) ⟨h1, h2⟩
      have hiT : i.val < T := by have := j.isLt; omega
      let kT : Fin T := ⟨i.val, hiT⟩
      have hidx_i : idxOfD i = kT.castSucc := Fin.ext rfl
      have hidx_j : idxOfD j = kT.succ := Fin.ext hj_eq
      simp only [astar, rOf_packParam, wMemOf_packParam]
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨b0, hb0, h0⟩ := hMstep_empty kT
        refine ⟨b0, (hlay_astar j b0).mpr (hidx_j ▸ hb0), fun u hu => ?_⟩
        have huL : u ∈ Lstar kT.castSucc := hidx_i ▸ (hlay_astar i u).mp hu
        rw [hwMemstar kT b0 hb0 u huL]
        exact h0 u huL
      · intro b u hb hu
        have hbL : b ∈ Lstar kT.succ := hidx_j ▸ (hlay_astar j b).mp hb
        have huL : u ∈ Lstar kT.castSucc := hidx_i ▸ (hlay_astar i u).mp hu
        obtain ⟨b', hb', hspec⟩ := hMstep_add kT b hbL u huL
        refine ⟨b', (hlay_astar j b').mpr (hidx_j ▸ hb'), fun w hw => ?_⟩
        have hwL : w ∈ Lstar kT.castSucc := hidx_i ▸ (hlay_astar i w).mp hw
        rw [hwMemstar kT b' hb' w hwL, hwMemstar kT b hbL w hwL]
        exact hspec w hwL
      · intro b1 b2 hb1 hb2 hiff
        have hb1L : b1 ∈ Lstar kT.succ := hidx_j ▸ (hlay_astar j b1).mp hb1
        have hb2L : b2 ∈ Lstar kT.succ := hidx_j ▸ (hlay_astar j b2).mp hb2
        refine hMstep_ext kT b1 hb1L b2 hb2L fun u huL => ?_
        have hu : inLayer nbhd_p rel_p G astar (eD i) u := (hlay_astar i u).mpr (hidx_i ▸ huL)
        rw [← hwMemstar kT b1 hb1L u huL, ← hwMemstar kT b2 hb2L u huL]
        exact hiff u hu
  -- astar is validTower because no a' has |D_{a'}| > T + 1 = |D_{astar}|
  have hvt_astar : validTower nbhd_p rel_p G astar := by
    refine ⟨hvb_astar, ?_⟩
    rintro ⟨a', hvb', hbig⟩
    have hlt := card_lt_of_biggerDom nbhd_p rel_p G astar a' hbig
    have hle := hcard_le a' hvb'
    rw [hD_eq_Dstar, hDstar_card] at hlt
    omega
  -- Step 2: Uniform pinning for EVERY validTower a: |D_a| = T + 1
  have hpin : ∀ a, validTower nbhd_p rel_p G a →
      (Finset.univ.filter (fun z => inDom nbhd_p rel_p G a z)).card = T + 1 := by
    intro a ⟨hvb, hmax⟩
    set Da := Finset.univ.filter (fun z => inDom nbhd_p rel_p G a z)
    have hle : Da.card ≤ T + 1 := hcard_le a hvb
    by_contra hne
    have hlt : Da.card < Dstar.card := by rw [hDstar_card]; omega
    -- Pick injective r_cmp disjoint from Da ∪ Dstar
    have hcompl_card : k_r ≤ (Finset.univ \ (Da ∪ Dstar)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      have hu : (Da ∪ Dstar).card ≤ 2 * (T + 1) := by
        calc (Da ∪ Dstar).card ≤ Da.card + Dstar.card := Finset.card_union_le _ _
          _ ≤ (T + 1) + (T + 1) := by rw [hDstar_card]; omega
          _ = 2 * (T + 1) := by ring
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨Rcmp, hRcmp_sub, hRcmp_card⟩ := Finset.exists_subset_card_eq hcompl_card
    let eR := Rcmp.equivFin.symm.trans (Equiv.refl _)
    let r_cmp : Fin k_r → Fin n := fun i => (Rcmp.equivFin.symm (Fin.cast hRcmp_card.symm i)).val
    have hrcmp_inj : Function.Injective r_cmp := by
      intro i j h
      have h1 : Rcmp.equivFin.symm (Fin.cast hRcmp_card.symm i) =
          Rcmp.equivFin.symm (Fin.cast hRcmp_card.symm j) := Subtype.ext h
      exact Fin.cast_injective hRcmp_card.symm (Rcmp.equivFin.symm.injective h1)
    have hrcmp_disj : ∀ i, r_cmp i ∉ Da ∧ r_cmp i ∉ Dstar := by
      intro i
      have hmem := hRcmp_sub (Rcmp.equivFin.symm (Fin.cast hRcmp_card.symm i)).property
      rw [Finset.mem_sdiff, Finset.mem_union] at hmem
      exact ⟨fun h => hmem.2 (Or.inl h), fun h => hmem.2 (Or.inr h)⟩
    -- Use exists_symm_bigger_rel + UnivPairs(r_cmp) to witness biggerDom G a astar
    obtain ⟨Rbig, hRsymm, hRirr, h1, h2, h3⟩ := exists_symm_bigger_rel Da Dstar hlt
    let F : Finset (Sym2 (Fin n)) :=
      ((Da \ Dstar) ×ˢ (Dstar \ Da)).image (fun p => s(p.1, p.2))
    have hFcard : F.card ≤ M := by
      calc F.card ≤ ((Da \ Dstar) ×ˢ (Dstar \ Da)).card := Finset.card_image_le
        _ = (Da \ Dstar).card * (Dstar \ Da).card := Finset.card_product _ _
        _ ≤ (T + 1) * (T + 1) :=
          Nat.mul_le_mul ((Finset.card_le_card Finset.sdiff_subset).trans hle)
            ((Finset.card_le_card Finset.sdiff_subset).trans (by rw [hDstar_card]))
        _ = (T + 1) ^ 2 := (sq _).symm
        _ ≤ max (2 * (tower T) ^ 2) ((T + 1) ^ 2) := le_max_right _ _
        _ ≤ M := le_max_right _ _
    have hFdiag : ∀ e ∈ F, ¬ e.IsDiag := by
      intro e he
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
      rw [Sym2.mk_isDiag_iff]
      have hx := Finset.mem_sdiff.mp (Finset.mem_product.mp hxy).1
      have hy := Finset.mem_sdiff.mp (Finset.mem_product.mp hxy).2
      exact fun h => hy.2 (h ▸ hx.1)
    have hFr : ∀ e ∈ F, ∀ i, r_cmp i ∉ e := by
      intro e he i hmem
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
      have hx := (Finset.mem_sdiff.mp (Finset.mem_product.mp hxy).1).1
      have hy := (Finset.mem_sdiff.mp (Finset.mem_product.mp hxy).2).1
      rw [Sym2.mem_iff] at hmem
      rcases hmem with h | h
      · exact (hrcmp_disj i).1 (h ▸ hx)
      · exact (hrcmp_disj i).2 (h ▸ hy)
    let f : Sym2 (Fin n) → Bool := fun e =>
      decide (∃ x ∈ Da \ Dstar, ∃ y ∈ Dstar \ Da, s(x, y) = e ∧ Rbig x y)
    obtain ⟨v, hv⟩ := hUniv r_cmp hrcmp_inj F hFcard hFdiag hFr f
    have hv_iff : ∀ x ∈ Da \ Dstar, ∀ y ∈ Dstar \ Da,
        evalRel rel_p G r_cmp v x y ↔ Rbig x y := by
      intro x hx y hy
      rw [hv x y (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)]
      simp only [f, decide_eq_true_eq]
      constructor
      · rintro ⟨x', hx', y', hy', heq, hR⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hR
        · exact absurd (Finset.mem_sdiff.mp hx').1 (Finset.mem_sdiff.mp hy).2
      · intro hR
        exact ⟨x, hx, y, hy, rfl, hR⟩
    have hbig : biggerDom nbhd_p rel_p G a astar := by
      refine ⟨r_cmp, v, ?_, ?_, ?_⟩
      · intro x hx hnx'
        have hx' : x ∈ Da \ Dstar := Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, fun h => hnx' ((hdom_astar x).mpr h)⟩
        obtain ⟨y, hy, hRxy, huniq⟩ := h1 x hx'
        refine ⟨y, (hdom_astar y).mpr (Finset.mem_sdiff.mp hy).1,
          fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
          (hv_iff x hx' y hy).mpr hRxy, fun y' hy' hny' hrel => ?_⟩
        have hy'm : y' ∈ Dstar \ Da := Finset.mem_sdiff.mpr
          ⟨(hdom_astar y').mp hy', fun h => hny' (Finset.mem_filter.mp h).2⟩
        exact huniq y' hy'm ((hv_iff x hx' y' hy'm).mp hrel)
      · intro y x1 x2 hy hny hx1 hnx1 hx2 hnx2 hrel1 hrel2
        have hym : y ∈ Dstar \ Da := Finset.mem_sdiff.mpr
          ⟨(hdom_astar y).mp hy, fun h => hny (Finset.mem_filter.mp h).2⟩
        have hx1m : x1 ∈ Da \ Dstar := Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, fun h => hnx1 ((hdom_astar x1).mpr h)⟩
        have hx2m : x2 ∈ Da \ Dstar := Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩, fun h => hnx2 ((hdom_astar x2).mpr h)⟩
        exact h2 y hym x1 hx1m x2 hx2m ((hv_iff x1 hx1m y hym).mp hrel1)
          ((hv_iff x2 hx2m y hym).mp hrel2)
      · obtain ⟨y0, hy0, hno⟩ := h3
        refine ⟨y0, (hdom_astar y0).mpr (Finset.mem_sdiff.mp hy0).1,
          fun h => (Finset.mem_sdiff.mp hy0).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
          fun x hx hnx' hrel => ?_⟩
        have hxm : x ∈ Da \ Dstar := Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, fun h => hnx' ((hdom_astar x).mpr h)⟩
        exact hno x hxm ((hv_iff x hxm y0 hy0).mp hrel)
    exact hmax ⟨astar, hvb_astar, hbig⟩
  -- Step 3: Assemble both halves of the conclusion
  refine ⟨?_, ?_⟩
  · refine ⟨astar, Dstar, ?_, ?_, by rw [hDstar_card]; omega⟩
    · refine ⟨(hreal_valid astar).mpr hvt_astar, fun x => ?_,
        Finset.card_pos.mp (by omega), ?_, ?_, ?_⟩
      · rw [hreal_dom astar x, hdom_astar x]
      · intro x hx
        dsimp only
        rw [hreal_lt astar x x, hlt_astar x hx x hx]
        exact hlt_irr x hx
      · intro x hx y hy z hz h1 h2
        rw [hreal_lt astar x y, hlt_astar x hx y hy] at h1
        rw [hreal_lt astar y z, hlt_astar y hy z hz] at h2
        rw [hreal_lt astar x z, hlt_astar x hx z hz]
        exact hlt_trans x hx y hy z hz h1 h2
      · intro x hx y hy
        dsimp only
        rw [hreal_lt astar x y, hlt_astar x hx y hy, hreal_lt astar y x, hlt_astar y hy x hx]
        exact hlt_tri x hx y hy
    · -- UNIV for mem_φ on Dstar
      intro U hU
      let F : Finset (Sym2 (Fin n)) := Dstar.image (fun x => s(x0star, x))
      have hFcard : F.card ≤ M := by
        calc F.card ≤ Dstar.card := Finset.card_image_le
          _ = T + 1 := hDstar_card
          _ ≤ (T + 1) ^ 2 := by nlinarith
          _ ≤ max (2 * (tower T) ^ 2) ((T + 1) ^ 2) := le_max_right _ _
          _ ≤ M := le_max_right _ _
      have hFdiag : ∀ e ∈ F, ¬ e.IsDiag := by
        intro e he
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        rw [Sym2.mk_isDiag_iff]
        exact fun h => hx0_notA (h ▸ hDstar_sub hx)
      have hFr : ∀ e ∈ F, ∀ i, rstar i ∉ e := by
        intro e he i hmem
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        rw [Sym2.mem_iff] at hmem
        rcases hmem with h | h
        · exact hx0_notR (h ▸ Finset.mem_image_of_mem rstar (Finset.mem_univ i))
        · exact ((hAstar_mem x).mp (hDstar_sub hx)).2 i h.symm
      let f : Sym2 (Fin n) → Bool := fun e => decide (∃ x ∈ U, s(x0star, x) = e)
      obtain ⟨v, hv⟩ := hUniv rstar hrstar_inj F hFcard hFdiag hFr f
      refine ⟨v, fun x hx => ?_⟩
      rw [hreal_mem astar v x]
      simp only [astar, rOf_packParam, x0Of_packParam]
      rw [hv x0star x (Finset.mem_image_of_mem _ hx)]
      simp only [f, decide_eq_true_eq]
      constructor
      · rintro ⟨x', hx', heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact hx'
        · exact absurd (h1 ▸ hDstar_sub hx) hx0_notA
      · intro hxU
        exact ⟨x, hxU, rfl⟩
  · intro a D ⟨hval, hdom, _, _, _, _⟩
    have hvt := (hreal_valid a).mp hval
    have hDeq : D = Finset.univ.filter (fun z => inDom nbhd_p rel_p G a z) := by
      ext z
      rw [hdom z, hreal_dom a z]
      simp
    rw [hDeq, hpin a hvt]
    omega

end TowerFormulas

end ShelahSpencerZeroOneLaw.LogicTower
