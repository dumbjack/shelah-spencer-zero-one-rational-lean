module

public import Mathlib
public import Solution.LogicTower

/-!
# Strictly Balanced `(3p, 3q)`-Cycle Extension for `H2`

For any `2 ≤ p < q`, let `P = 3 * p ≥ 6` and `Q = 3 * q`, so `k_n = Q - P = 3 * (q - p) ≥ 3`.
We construct the `P`-cycle `z_0 ~ z_1 ~ ... ~ z_{P-1} ~ z_0` (`P` internal edges) with
`Q - P` root edges distributed via the Sturmian/Beatty degree sequence:
`degH2 P Q j = ((j + 1) * (Q - P)) / P - (j * (Q - P)) / P`.

We prove the exact strict-balance inequality:
for every nonempty proper subset `S ⊂ Fin P`,
`P * (internalEdgesH2 P S + ∑ j ∈ S, degH2 P Q j) ≤ S.card * Q - 1`.

We also construct the corresponding first-order neighborhood predicate `nbhdPredH2 p q`.
-/

@[expose] public section

open FirstOrder Finset
open scoped Classical

namespace ShelahSpencerZeroOneLaw.H2Balanced

open ShelahSpencerZeroOneLaw.LogicTower

/-! ## Part 1: Degree Distribution and Root Assignment -/

/-- Number of root edges attached to cycle vertex `j : Fin P`. -/
def degH2 (P Q : ℕ) (j : Fin P) : ℕ :=
  ((j.val + 1) * (Q - P)) / P - (j.val * (Q - P)) / P

/-- Prefix sum boundary for vertex `k : ℕ`: `(k * (Q - P)) / P`. -/
def prefH2 (P Q k : ℕ) : ℕ := (k * (Q - P)) / P

lemma prefH2_mono (P Q : ℕ) : Monotone (prefH2 P Q) := fun _ _ h =>
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

lemma prefH2_zero (P Q : ℕ) : prefH2 P Q 0 = 0 := by simp [prefH2]

lemma prefH2_self {P Q : ℕ} (hP : 0 < P) : prefH2 P Q P = Q - P := by
  simp [prefH2, Nat.mul_div_cancel_left _ hP]

lemma prefH2_add_period {P Q : ℕ} (hP : 0 < P) (k : ℕ) :
    prefH2 P Q (k + P) = prefH2 P Q k + (Q - P) := by
  dsimp only [prefH2]
  rw [add_mul, mul_comm P (Q - P), Nat.add_mul_div_right _ _ hP]

lemma degH2_eq_sub (P Q : ℕ) (j : Fin P) :
    degH2 P Q j = prefH2 P Q (j.val + 1) - prefH2 P Q j.val := rfl

lemma degH2_periodic {P Q : ℕ} (hP : 0 < P) (k : ℕ) :
    prefH2 P Q (k + 1) - prefH2 P Q k =
    degH2 P Q ⟨k % P, Nat.mod_lt k hP⟩ := by
  have hk : k = k % P + P * (k / P) := by
    have := Nat.div_add_mod k P; omega
  have hstep : ∀ m a : ℕ, prefH2 P Q (a + P * m) = prefH2 P Q a + m * (Q - P) := by
    intro m
    induction m with
    | zero => intro a; simp
    | succ m ih =>
      intro a
      rw [show a + P * (m + 1) = (a + P * m) + P by ring, prefH2_add_period hP, ih]
      ring
  have h1 : prefH2 P Q (k + 1) = prefH2 P Q (k % P + 1) + (k / P) * (Q - P) := by
    conv_lhs => rw [hk, show k % P + P * (k / P) + 1 = (k % P + 1) + P * (k / P) by ring]
    exact hstep (k / P) (k % P + 1)
  have h2 : prefH2 P Q k = prefH2 P Q (k % P) + (k / P) * (Q - P) := by
    conv_lhs => rw [hk]
    exact hstep (k / P) (k % P)
  rw [h1, h2, degH2_eq_sub]
  dsimp only
  have hmono : prefH2 P Q (k % P) ≤ prefH2 P Q (k % P + 1) := prefH2_mono P Q (Nat.le_succ _)
  omega

/-- Every `t < Q - P` falls into a unique prefix interval `[prefH2 P Q j, prefH2 P Q (j + 1))`. -/
lemma exists_unique_host {P Q : ℕ} (hP : 0 < P) (t : Fin (Q - P)) :
    ∃! j : Fin P, prefH2 P Q j.val ≤ t.val ∧ t.val < prefH2 P Q (j.val + 1) := by
  -- Existence: take the largest `j < P` with `prefH2 P Q j ≤ t.val`
  have hex : ∃ j : Fin P, prefH2 P Q j.val ≤ t.val ∧ t.val < prefH2 P Q (j.val + 1) := by
    have hne : (Finset.univ.filter (fun j : Fin P => prefH2 P Q j.val ≤ t.val)).Nonempty :=
      ⟨⟨0, hP⟩, by simp [prefH2_zero]⟩
    set S := Finset.univ.filter (fun j : Fin P => prefH2 P Q j.val ≤ t.val)
    set j := S.max' hne
    have hj_mem : j ∈ S := Finset.max'_mem S hne
    have hj_le : prefH2 P Q j.val ≤ t.val := (Finset.mem_filter.mp hj_mem).2
    refine ⟨j, hj_le, ?_⟩
    by_contra hnot
    push Not at hnot
    by_cases hlast : j.val + 1 < P
    · let j' : Fin P := ⟨j.val + 1, hlast⟩
      have hj'_mem : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      have hle' : j' ≤ j := Finset.le_max' S j' hj'_mem
      exact absurd hle' (by simp [Fin.le_def, j'])
    · have heq : j.val + 1 = P := by omega
      rw [heq, prefH2_self hP] at hnot
      exact absurd hnot (by omega)
  rcases hex with ⟨j, hj1, hj2⟩
  refine ⟨j, ⟨hj1, hj2⟩, ?_⟩
  rintro j' ⟨hj'1, hj'2⟩
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : prefH2 P Q (j'.val + 1) ≤ prefH2 P Q j.val := prefH2_mono P Q (by omega)
    omega
  · have hmono : prefH2 P Q (j.val + 1) ≤ prefH2 P Q j'.val := prefH2_mono P Q (by omega)
    omega

/-- The unique cycle vertex `j : Fin P` hosting root `t : Fin (Q - P)`. -/
noncomputable def rootHostH2 (P Q : ℕ) (hP : 0 < P) (t : Fin (Q - P)) : Fin P :=
  Classical.choose (exists_unique_host hP t).exists

lemma rootHostH2_spec {P Q : ℕ} (hP : 0 < P) (t : Fin (Q - P)) :
    prefH2 P Q (rootHostH2 P Q hP t).val ≤ t.val ∧
    t.val < prefH2 P Q ((rootHostH2 P Q hP t).val + 1) :=
  Classical.choose_spec (exists_unique_host hP t).exists

lemma rootHostH2_eq_iff {P Q : ℕ} (hP : 0 < P) (t : Fin (Q - P)) (j : Fin P) :
    rootHostH2 P Q hP t = j ↔
      prefH2 P Q j.val ≤ t.val ∧ t.val < prefH2 P Q (j.val + 1) := by
  constructor
  · rintro rfl; exact rootHostH2_spec hP t
  · intro h
    exact (exists_unique_host hP t).unique (rootHostH2_spec hP t) h

/-- The number of roots assigned to cycle vertex `j` equals `degH2 P Q j`. -/
lemma card_filter_rootHostH2 {P Q : ℕ} (hP : 0 < P) (j : Fin P) :
    (Finset.univ.filter (fun t : Fin (Q - P) => rootHostH2 P Q hP t = j)).card = degH2 P Q j := by
  have hle : prefH2 P Q (j.val + 1) ≤ Q - P := by
    rw [← prefH2_self hP]; exact prefH2_mono P Q (by omega)
  have hmono : prefH2 P Q j.val ≤ prefH2 P Q (j.val + 1) := prefH2_mono P Q (by omega)
  let I : Finset ℕ := Finset.Ico (prefH2 P Q j.val) (prefH2 P Q (j.val + 1))
  have hbij : (Finset.univ.filter (fun t : Fin (Q - P) => rootHostH2 P Q hP t = j)).card = I.card := by
    refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht
      have hs := (rootHostH2_eq_iff hP t j).mp ht.2
      exact Finset.mem_Ico.mpr hs
    · intro t1 _ t2 _ h; exact Fin.ext h
    · intro a ha
      rw [Finset.mem_Ico] at ha
      refine ⟨⟨a, by omega⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (rootHostH2_eq_iff hP ⟨a, by omega⟩ j).mpr ha⟩
  rw [hbij, Nat.card_Ico, degH2_eq_sub]

/-- Total root edges in a subset `S ⊆ Fin P`. -/
def rootEdgesH2 (P Q : ℕ) (S : Finset (Fin P)) : ℕ :=
  ∑ j ∈ S, degH2 P Q j

lemma card_roots_in_S {P Q : ℕ} (hP : 0 < P) (S : Finset (Fin P)) :
    (Finset.univ.filter (fun t : Fin (Q - P) => rootHostH2 P Q hP t ∈ S)).card =
    rootEdgesH2 P Q S := by
  have hpart :
      (Finset.univ.filter (fun t : Fin (Q - P) => rootHostH2 P Q hP t ∈ S)) =
      S.biUnion (fun j => Finset.univ.filter (fun t : Fin (Q - P) => rootHostH2 P Q hP t = j)) := by
    ext t; simp
  rw [hpart, Finset.card_biUnion]
  · simp_rw [card_filter_rootHostH2 hP]; rfl
  · intro j1 _ j2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_filter] at ht1 ht2
    exact hne (ht1.2.symm.trans ht2.2)

/-! ## Part 2: Cyclic Internal Edges and Strict Balance Proof -/

/-- Next vertex on the `P`-cycle. -/
def cycNext {P : ℕ} (hP : 0 < P) (j : Fin P) : Fin P :=
  ⟨(j.val + 1) % P, Nat.mod_lt _ hP⟩

/-- Previous vertex on the `P`-cycle. -/
def cycPrev {P : ℕ} (hP : 0 < P) (j : Fin P) : Fin P :=
  ⟨(j.val + P - 1) % P, Nat.mod_lt _ hP⟩

lemma cycNext_cycPrev {P : ℕ} (hP : 0 < P) (j : Fin P) :
    cycNext hP (cycPrev hP j) = j := by
  apply Fin.ext
  dsimp only [cycNext, cycPrev]
  have hj := j.isLt
  by_cases h0 : j.val = 0
  · rw [h0]; simp [Nat.sub_add_cancel hP]
  · have h1 : (j.val + P - 1) % P = j.val - 1 := by
      have : j.val + P - 1 = (j.val - 1) + P := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]

lemma cycPrev_cycNext {P : ℕ} (hP : 0 < P) (j : Fin P) :
    cycPrev hP (cycNext hP j) = j := by
  apply Fin.ext
  dsimp only [cycNext, cycPrev]
  have hj := j.isLt
  by_cases hlast : j.val + 1 = P
  · rw [hlast, Nat.mod_self]; simp [Nat.mod_eq_of_lt (by omega : P - 1 < P)]; omega
  · have h1 : (j.val + 1) % P = j.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, show j.val + 1 + P - 1 = j.val + P by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Number of internal cycle edges `(j, cycNext j)` with both endpoints in `S`. -/
def internalEdgesH2 {P : ℕ} (hP : 0 < P) (S : Finset (Fin P)) : ℕ :=
  (S.filter (fun j => cycPrev hP j ∈ S)).card

/-- Total edges of `C(P, Q)` with both endpoints in `R ∪ S`. -/
def totalEdgesH2 {P : ℕ} (hP : 0 < P) (Q : ℕ) (S : Finset (Fin P)) : ℕ :=
  internalEdgesH2 hP S + rootEdgesH2 P Q S

/-- Key integer Beatty bound on any contiguous interval of length `ℓ`:
`P * (prefH2 P Q (k + ℓ) - prefH2 P Q k) ≤ ℓ * (Q - P) + (P - 1)`. -/
lemma beatty_interval_bound {P Q : ℕ} (hP : 0 < P) (k ℓ : ℕ) :
    P * (prefH2 P Q (k + ℓ) - prefH2 P Q k) ≤ ℓ * (Q - P) + (P - 1) := by
  dsimp only [prefH2]
  have h1 : P * (((k + ℓ) * (Q - P)) / P) ≤ (k + ℓ) * (Q - P) := by
    rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have h2 : k * (Q - P) < P * ((k * (Q - P)) / P) + P := by
    have := Nat.lt_div_mul_add (a := k * (Q - P)) hP
    linarith
  have hmono : (k * (Q - P)) / P ≤ ((k + ℓ) * (Q - P)) / P :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
  rw [Nat.mul_sub]
  have hadd : (k + ℓ) * (Q - P) = k * (Q - P) + ℓ * (Q - P) := add_mul k ℓ (Q - P)
  omega

/-- Sum of `degH2 P Q` over a contiguous cyclic arc `k, k+1, ..., k+ℓ-1 (mod P)` (`ℓ ≤ P`). -/
lemma sum_degH2_arc {P Q : ℕ} (hP : 0 < P) (k ℓ : ℕ) :
    ∑ i ∈ Finset.range ℓ, degH2 P Q ⟨(k + i) % P, Nat.mod_lt _ hP⟩ =
    prefH2 P Q (k + ℓ) - prefH2 P Q k := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, ← degH2_periodic hP (k + m)]
    have h1 : prefH2 P Q k ≤ prefH2 P Q (k + m) := prefH2_mono P Q (by omega)
    have h2 : prefH2 P Q (k + m) ≤ prefH2 P Q (k + m + 1) := prefH2_mono P Q (by omega)
    rw [show k + (m + 1) = k + m + 1 by omega]
    omega

/-- **Main Strict Balance Theorem for `C(P, Q)`**:
For any `3 ≤ P`, `P < Q`, and any nonempty proper subset `S ⊂ Fin P`,
`P * totalEdgesH2 hP Q S ≤ S.card * Q - 1`. -/
theorem strict_balance_h2 {P Q : ℕ} (hP3 : 3 ≤ P) (hQP : P < Q)
    (S : Finset (Fin P)) (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    P * totalEdgesH2 (by omega : 0 < P) Q S ≤ S.card * Q - 1 := by
  have hP : 0 < P := by omega
  -- Let `Starts = {j ∈ S | cycPrev j ∉ S}` (the start vertices of the connected components of `S`).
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
  -- Prove `Starts.Nonempty` (since `S` is nonempty and proper).
  have hStarts_ne : Starts.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hclosed : ∀ j : Fin P, j ∈ S → cycPrev hP j ∈ S := by
      intro j hj
      by_contra hnot
      have : j ∈ Starts := Finset.mem_filter.mpr ⟨hj, hnot⟩
      rw [hempty] at this; exact Finset.notMem_empty j this
    -- Walk backwards `P` steps from any `j0 ∈ S` to show every `k : Fin P` is in `S`
    rcases hne with ⟨j0, hj0⟩
    have hwalk : ∀ m : ℕ, ⟨(j0.val + P * m - m) % P, Nat.mod_lt _ hP⟩ ∈ S := by
      intro m
      induction m with
      | zero => simpa [Nat.mod_eq_of_lt j0.isLt] using hj0
      | succ m ih =>
        have hstep := hclosed _ ih
        convert hstep using 1
        apply Fin.ext
        dsimp only [cycPrev]
        have hge : m ≤ P * m := Nat.le_mul_of_pos_left m hP
        have h1 : (j0.val + P * m - m) % P + P - 1 ≡ j0.val + P * (m + 1) - (m + 1) [MOD P] := by
          have ha : j0.val + P * m - m = P * ((j0.val + P * m - m) / P) + (j0.val + P * m - m) % P :=
            (Nat.div_add_mod _ _).symm
          have hPm : P * (m + 1) = P * m + P := by ring
          have hb : j0.val + P * (m + 1) - (m + 1) = (j0.val + P * m - m) + (P - 1) := by omega
          rw [hb, ha, Nat.ModEq]
          rw [show P * ((j0.val + P * m - m) / P) + (j0.val + P * m - m) % P + (P - 1) =
              ((j0.val + P * m - m) % P + P - 1) + P * ((j0.val + P * m - m) / P) by omega,
            Nat.add_mul_mod_self_left, Nat.mul_add_mod, Nat.mod_mod]
        exact h1.symm
    apply hproper
    ext k
    simp only [Finset.mem_univ, iff_true]
    let m := (j0.val + P - k.val) % P
    have hm := hwalk m
    convert hm using 1
    apply Fin.ext
    have hk := k.isLt
    have hj := j0.isLt
    have hm_lt : m < P := Nat.mod_lt _ hP
    have hge : m ≤ P * m := Nat.le_mul_of_pos_left m hP
    have hmod : (j0.val + P * m - m) % P = k.val := by
      by_cases hm0 : m = 0
      · have hjk : j0.val = k.val := by
          dsimp only [m] at hm0
          have : j0.val + P - k.val = P := by
            have hd := Nat.dvd_of_mod_eq_zero hm0
            rcases hd with ⟨c, hc⟩
            have hc1 : c = 1 := by
              rcases c with _ | _ | c
              · omega
              · rfl
              · have hlt2 : j0.val + P - k.val < 2 * P := by omega
                nlinarith only [hc, hlt2, hP]
            subst hc1; omega
          omega
        simp [hm0, hjk, Nat.mod_eq_of_lt hk]
      · have hPm : P * m = P * (m - 1) + P := by
          cases hm_eq : m with
          | zero => exact absurd hm_eq hm0
          | succ m' => simp [Nat.mul_succ]
        have h1 : j0.val + P * m - m = (j0.val + P - m) + P * (m - 1) := by omega
        rw [h1, Nat.add_mul_mod_self_left]
        have hsub : (j0.val + P - m) % P = k.val := by
          dsimp only [m]
          by_cases hle : k.val ≤ j0.val
          · have : (j0.val + P - k.val) % P = j0.val - k.val := by
              rw [show j0.val + P - k.val = (j0.val - k.val) + P by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [this, show j0.val + P - (j0.val - k.val) = k.val + P by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hk]
          · have : (j0.val + P - k.val) % P = j0.val + P - k.val :=
              Nat.mod_eq_of_lt (by omega)
            rw [this, show j0.val + P - (j0.val + P - k.val) = k.val by omega,
              Nat.mod_eq_of_lt hk]
        exact hsub
    exact hmod.symm
  -- Now prove by strong induction on `S.card` that for any `S ⊂ Fin P` (`S ≠ Finset.univ`),
  -- `P * rootEdgesH2 P Q S ≤ S.card * (Q - P) + Starts.card * (P - 1)`.
  have hroot_bound : ∀ (T : Finset (Fin P)), T ≠ Finset.univ →
      P * rootEdgesH2 P Q T ≤
      T.card * (Q - P) + (T.filter (fun j => cycPrev hP j ∉ T)).card * (P - 1) := by
    intro T
    induction hcard : T.card using Nat.strong_induction_on generalizing T with
    | ind n ih =>
      intro hT_proper
      by_cases hT_empty : T = ∅
      · subst hT_empty; simp [rootEdgesH2]
      · have hT_ne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT_empty
        -- Find a start vertex `s ∈ T` with `cycPrev s ∉ T`
        -- (same backward-walk argument, or take any `u ∉ T` and walk forward until hitting `T`!)
        have hStart_ex : ∃ s ∈ T, cycPrev hP s ∉ T := by
          have hex_out : ∃ u : Fin P, u ∉ T := by
            by_contra hall; push Not at hall
            exact hT_proper (Finset.eq_univ_iff_forall.mpr hall)
          rcases hex_out with ⟨u, hu⟩
          rcases hT_ne with ⟨v, hv⟩
          -- Let `d` be the smallest `m ≥ 1` such that `(u + m) % P ∈ T`
          have hex_m : ∃ m : ℕ, 1 ≤ m ∧ ⟨(u.val + m) % P, Nat.mod_lt _ hP⟩ ∈ T := by
            let m := (v.val + P - u.val) % P
            by_cases hm0 : m = 0
            · refine ⟨P, by omega, ?_⟩
              have huv : u = v := by
                apply Fin.ext; dsimp only [m] at hm0
                have hd := Nat.dvd_of_mod_eq_zero hm0
                rcases hd with ⟨c, hc⟩
                have hc1 : c = 1 := by
                  rcases c with _ | _ | c
                  · omega
                  · rfl
                  · have hlt2 : v.val + P - u.val < 2 * P := by
                      have := u.isLt; have := v.isLt; omega
                    nlinarith only [hc, hlt2, hP]
                subst hc1; omega
              subst huv; exact absurd hv hu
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
          refine ⟨⟨(u.val + m0) % P, Nat.mod_lt _ hP⟩, hm0_spec.2, ?_⟩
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
            have hlt : m0 - 1 < m0 := by omega
            exact Nat.find_min hex_m hlt ⟨by omega, hmem⟩
        rcases hStart_ex with ⟨s, hs_mem, hs_prev⟩
        -- Let `ℓ ≥ 1` be the length of the contiguous component of `T` starting at `s`.
        have hex_out2 : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ⟨(s.val + ℓ) % P, Nat.mod_lt _ hP⟩ ∉ T := by
          refine ⟨P - 1, by omega, ?_⟩
          have : ⟨(s.val + (P - 1)) % P, Nat.mod_lt _ hP⟩ = cycPrev hP s := by
            apply Fin.ext; dsimp only [cycPrev]
            rw [show s.val + (P - 1) = s.val + P - 1 by omega]
          rw [this]; exact hs_prev
        let ℓ := Nat.find hex_out2
        have hℓ_spec := Nat.find_spec hex_out2
        have hℓ_pos : 1 ≤ ℓ := hℓ_spec.1
        have hℓ_le : ℓ ≤ P - 1 := Nat.find_min' hex_out2 ⟨by omega, by
          have : ⟨(s.val + (P - 1)) % P, Nat.mod_lt _ hP⟩ = cycPrev hP s := by
            apply Fin.ext; dsimp only [cycPrev]
            rw [show s.val + (P - 1) = s.val + P - 1 by omega]
          rw [this]; exact hs_prev⟩
        -- Define the arc `A = { (s + i) % P | i < ℓ }`
        let arcFn : ℕ → Fin P := fun i => ⟨(s.val + i) % P, Nat.mod_lt _ hP⟩
        let A : Finset (Fin P) := (Finset.range ℓ).image arcFn
        have harc_inj : Set.InjOn arcFn (Finset.range ℓ : Set ℕ) := by
          intro i hi j hj heq
          simp only [Finset.coe_range, Set.mem_Iio] at hi hj
          have hv : (s.val + i) % P = (s.val + j) % P := congrArg Fin.val heq
          have hiP : i < P := by omega
          have hjP : j < P := by omega
          have : (s.val + i) % P = (s.val + j) % P := hv
          -- Since `i, j < P`, `(s + i) ≡ (s + j) [MOD P] → i = j`
          have hmod_i : (s.val + i) % P = if s.val + i < P then s.val + i else s.val + i - P := by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have : s.val + i = (s.val + i - P) + P := by omega
              conv_lhs => rw [this]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := s.isLt; omega)]
          have hmod_j : (s.val + j) % P = if s.val + j < P then s.val + j else s.val + j - P := by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have : s.val + j = (s.val + j - P) + P := by omega
              conv_lhs => rw [this]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := s.isLt; omega)]
          rw [hmod_i, hmod_j] at hv
          split_ifs at hv <;> omega
        have hA_card : A.card = ℓ := by
          rw [Finset.card_image_of_injOn harc_inj, Finset.card_range]
        have hA_sub : A ⊆ T := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          rw [Finset.mem_range] at hi
          by_cases hi0 : i = 0
          · subst hi0; simpa [arcFn, Nat.mod_eq_of_lt s.isLt] using hs_mem
          · by_contra hnot
            exact Nat.find_min hex_out2 hi ⟨by omega, hnot⟩
        -- Remove `A` from `T`: let `T' = T \ A`
        let T' := T \ A
        have hT'_card : T'.card = T.card - ℓ := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA_sub, hA_card]
        have hT'_lt : T'.card < n := by
          have : ℓ ≤ T.card := by rw [← hA_card]; exact Finset.card_le_card hA_sub
          omega
        have hT'_proper : T' ≠ Finset.univ := by
          intro heq
          have : s ∈ T' := by rw [heq]; exact Finset.mem_univ s
          have hsA : s ∈ A := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega),
            Fin.ext (by simp [arcFn, Nat.mod_eq_of_lt s.isLt])⟩
          exact (Finset.mem_sdiff.mp this).2 hsA
        -- Key: the start vertices of `T` are `{s}` plus the start vertices of `T'`!
        have hStarts_eq :
            T.filter (fun j => cycPrev hP j ∉ T) =
            insert s (T'.filter (fun j => cycPrev hP j ∉ T')) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff, T']
          constructor
          · rintro ⟨hjT, hjprev⟩
            by_cases hjs : j = s
            · exact Or.inl hjs
            · right
              have hj_notA : j ∉ A := by
                intro hjA
                rcases Finset.mem_image.mp hjA with ⟨i, hi, rfl⟩
                rw [Finset.mem_range] at hi
                have hi_pos : 1 ≤ i := by
                  by_contra hi0; push Not at hi0
                  have : i = 0 := by omega
                  subst this
                  exact hjs (Fin.ext (by simp [arcFn, Nat.mod_eq_of_lt s.isLt]))
                have hprev_eq : cycPrev hP (arcFn i) = arcFn (i - 1) := by
                  have hnext : cycNext hP (arcFn (i - 1)) = arcFn i := by
                    apply Fin.ext; dsimp only [cycNext, arcFn]
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                      show s.val + (i - 1) + 1 = s.val + i by omega]
                  rw [← hnext, cycPrev_cycNext]
                rw [hprev_eq] at hjprev
                have : arcFn (i - 1) ∈ A := Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), rfl⟩
                exact hjprev (hA_sub this)
              exact ⟨⟨hjT, hj_notA⟩, fun h => hjprev h.1⟩
          · rintro (rfl | ⟨⟨hjT, hj_notA⟩, hjprev⟩)
            · exact ⟨hs_mem, hs_prev⟩
            · refine ⟨hjT, ?_⟩
              intro hprevT
              by_cases hprevA : cycPrev hP j ∈ A
              · rcases Finset.mem_image.mp hprevA with ⟨i, hi, heq⟩
                rw [Finset.mem_range] at hi
                have hj_eq : j = arcFn (i + 1) := by
                  have h1 : cycNext hP (cycPrev hP j) = j := cycNext_cycPrev hP j
                  rw [← h1, ← heq]
                  apply Fin.ext; dsimp only [cycNext, arcFn]
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s.val + i + 1 = s.val + (i + 1) by omega]
                by_cases hlast : i + 1 < ℓ
                · exact hj_notA (hj_eq ▸ Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr hlast, rfl⟩)
                · have hi_eq : i + 1 = ℓ := by omega
                  rw [hj_eq, hi_eq] at hjT
                  exact hℓ_spec.2 hjT
              · exact hjprev ⟨hprevT, hprevA⟩
        have hs_not_in_T' : s ∉ T'.filter (fun j => cycPrev hP j ∉ T') := by
          intro h
          have hsA : s ∈ A := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega),
            Fin.ext (by simp [arcFn, Nat.mod_eq_of_lt s.isLt])⟩
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hsA
        have hStarts_card :
            (T.filter (fun j => cycPrev hP j ∉ T)).card =
            (T'.filter (fun j => cycPrev hP j ∉ T')).card + 1 := by
          rw [hStarts_eq, Finset.card_insert_of_notMem hs_not_in_T']
        -- Split `rootEdgesH2 P Q T = rootEdgesH2 P Q T' + rootEdgesH2 P Q A`
        have hroot_split : rootEdgesH2 P Q T = rootEdgesH2 P Q T' + rootEdgesH2 P Q A := by
          dsimp only [rootEdgesH2, T']
          have hdisj : Disjoint (T \ A) A := Finset.sdiff_disjoint
          have hunion : (T \ A) ∪ A = T := Finset.sdiff_union_of_subset hA_sub
          conv_lhs => rw [← hunion]
          exact Finset.sum_union hdisj
        have hA_sum : rootEdgesH2 P Q A = prefH2 P Q (s.val + ℓ) - prefH2 P Q s.val := by
          dsimp only [rootEdgesH2, A]
          rw [Finset.sum_image harc_inj]
          exact sum_degH2_arc hP s.val ℓ
        have hA_bound : P * rootEdgesH2 P Q A ≤ ℓ * (Q - P) + (P - 1) := by
          rw [hA_sum]; exact beatty_interval_bound hP s.val ℓ
        have hT'_bound := ih T'.card hT'_lt T' rfl hT'_proper
        have hcard_eq : T.card = T'.card + ℓ := by
          have : ℓ ≤ T.card := by rw [← hA_card]; exact Finset.card_le_card hA_sub
          omega
        rw [hroot_split, mul_add, ← hcard, hcard_eq, hStarts_card]
        nlinarith only [hA_bound, hT'_bound]
  -- Combine `hcard_split`, `hStarts_ne`, and `hroot_bound S hproper`!
  have hrb := hroot_bound S hproper
  have hc_pos : 1 ≤ Starts.card := Finset.one_le_card.mpr hStarts_ne
  dsimp only [totalEdgesH2]
  rw [mul_add]
  have hQ_eq : Q = P + (Q - P) := by omega
  have h1 : P * internalEdgesH2 hP S + P * Starts.card = P * S.card := by
    rw [← mul_add, ← hcard_split]
  have h2 : S.card * Q = S.card * P + S.card * (Q - P) := by
    conv_lhs => rw [hQ_eq, mul_add]
  have h3 : P * Starts.card = Starts.card * (P - 1) + Starts.card := by
    have : P = (P - 1) + 1 := by omega
    nlinarith only [this]
  have h4 : P * S.card = S.card * P := mul_comm P S.card
  have h5 : (S.filter (fun j => cycPrev hP j ∉ S)).card = Starts.card := rfl
  rw [h5] at hrb
  have hSQ : 1 ≤ S.card * Q := by
    have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr hne
    nlinarith only [hSpos, hQP, hP3]
  -- `P * internal + P * root ≤ (P * S - P * c) + (S * (Q - P) + c * (P - 1)) = S * Q - c ≤ S * Q - 1`
  omega

/-! ## Part 3: First-Order Neighborhood Formula `nbhdPredH2` -/

/-- Helper: existential quantification over `m` variables `Fin m → Fin n` on `DefPred (k + m)`. -/
def exMany : (m : ℕ) → ∀ {k : ℕ}, DefPred (k + m) → DefPred k
  | 0, _, P => P
  | m + 1, _, P => (exMany m P.ex)

lemma eval_exMany (m : ℕ) {k : ℕ} (P : DefPred (k + m)) {n : ℕ} (G : SimpleGraph (Fin n))
    (xs : Fin k → Fin n) :
    (exMany m P).1 n G xs ↔
      ∃ zs : Fin m → Fin n, P.1 n G (Fin.append xs zs) := by
  induction m generalizing k with
  | zero =>
    dsimp only [exMany]
    constructor
    · intro h; refine ⟨Fin.elim0, ?_⟩
      convert h using 1; ext i; simp [Fin.append, Fin.addCases]; rfl
    · rintro ⟨zs, h⟩
      convert h using 1; ext i; simp [Fin.append, Fin.addCases]; rfl
  | succ m ih =>
    dsimp only [exMany]
    rw [ih]
    constructor
    · rintro ⟨zs, z, hz⟩
      refine ⟨Fin.snoc zs z, ?_⟩
      convert hz using 1
      ext ⟨i, hi⟩
      by_cases h1 : i < k
      · simp [Fin.snoc, Fin.append, Fin.addCases, h1, show i < k + m by omega]
      · by_cases h2 : i < k + m
        · simp [Fin.snoc, Fin.append, Fin.addCases, h1, h2, show i - k < m by omega]
        · have heq : i = k + m := by omega
          subst heq
          simp [Fin.snoc, Fin.append, Fin.addCases, h1]
    · rintro ⟨zs, hz⟩
      refine ⟨Fin.init zs, zs (Fin.last m), ?_⟩
      convert hz using 1
      ext ⟨i, hi⟩
      by_cases h1 : i < k
      · simp [Fin.snoc, Fin.append, Fin.addCases, h1, show i < k + m by omega]
      · by_cases h2 : i < k + m
        · simp [Fin.snoc, Fin.append, Fin.addCases, Fin.init, h1, h2]
        · have heq : i = k + m := by omega
          subst heq
          simp [Fin.snoc, Fin.append, Fin.addCases, h1]
          rfl

/-- First-order neighborhood predicate `nbhdPredH2 p q` (`k_n = 3 * (q - p)`, `P = 3 * p`, `Q = 3 * q`):
`evalNbhd (nbhdPredH2 p q hp hq) G X z0` holds iff there exist `z_1, ..., z_{P-1}` such that
`z_0, ..., z_{P-1}` are pairwise distinct, disjoint from `range X`, form a `P`-cycle
`z_0 ~ z_1 ~ ... ~ z_{P-1} ~ z_0`, and every root `X t` (`t : Fin (3 * (q - p))`) is adjacent to
`z_{rootHostH2 (3*p) (3*q) _ t}`. -/
noncomputable def nbhdPredH2 (p q : ℕ) (hp : 2 ≤ p) : DefPred (3 * (q - p) + 1) :=
  let P := 3 * p
  let Q := 3 * q
  let kn := 3 * (q - p)
  have hP : 0 < P := by omega
  have hP1 : P = (P - 1) + 1 := by omega
  have hkn_eq : Q - P = kn := by dsimp only [P, Q, kn]; omega
  -- Indices in `Fin ((kn + 1) + (P - 1))`:
  -- `0 .. kn - 1` are roots `X 0 .. X (kn - 1)`,
  -- `kn` is `z_0`,
  -- `kn + 1 .. kn + P - 1` are `z_1 .. z_{P - 1}`.
  let idxRoot (t : Fin kn) : Fin ((kn + 1) + (P - 1)) := ⟨t.val, by omega⟩
  let idxZ (j : Fin P) : Fin ((kn + 1) + (P - 1)) := ⟨kn + j.val, by omega⟩
  let pInjR : DefPred ((kn + 1) + (P - 1)) :=
    DefPred.finAnd (m := kn) fun t1 =>
      DefPred.finAnd (m := kn) fun t2 =>
        if t1 = t2 then DefPred.eq (idxRoot t1) (idxRoot t1)
        else (DefPred.eq (idxRoot t1) (idxRoot t2)).not
  let pDistZ : DefPred ((kn + 1) + (P - 1)) :=
    DefPred.finAnd (m := P) fun i =>
      DefPred.finAnd (m := P) fun j =>
        if i = j then DefPred.eq (idxZ i) (idxZ i) else (DefPred.eq (idxZ i) (idxZ j)).not
  let pDisjR : DefPred ((kn + 1) + (P - 1)) :=
    DefPred.finAnd (m := P) fun j =>
      DefPred.finAnd (m := kn) fun t => (DefPred.eq (idxZ j) (idxRoot t)).not
  let pCyc : DefPred ((kn + 1) + (P - 1)) :=
    DefPred.finAnd (m := P) fun j => DefPred.adj (idxZ j) (idxZ (cycNext hP j))
  let pRoot : DefPred ((kn + 1) + (P - 1)) :=
    DefPred.finAnd (m := kn) fun t =>
      DefPred.adj (idxRoot t) (idxZ (rootHostH2 P Q hP ⟨t.val, by omega⟩))
  let body : DefPred ((kn + 1) + (P - 1)) :=
    (pInjR.and (pDistZ.and pDisjR)).and (pCyc.and pRoot)
  (exMany (P - 1) body).ofEquiv
    (fun n G xs =>
      Function.Injective (fun t : Fin kn => xs t.castSucc) ∧
      ∃ z : Fin P → Fin n,
        z ⟨0, hP⟩ = xs (Fin.last kn) ∧
        Function.Injective z ∧
        (∀ j : Fin P, ∀ t : Fin kn, z j ≠ xs t.castSucc) ∧
        (∀ j : Fin P, G.Adj (z j) (z (cycNext hP j))) ∧
        (∀ t : Fin kn, G.Adj (xs t.castSucc) (z (rootHostH2 P Q hP ⟨t.val, by omega⟩))))
    (by
      intro n G xs
      rw [eval_exMany]
      constructor
      · rintro ⟨zs, ⟨hinjR, hdist, hdisj⟩, ⟨hcyc, hroot⟩⟩
        have hrt_all : ∀ t : Fin kn, Fin.append xs zs (idxRoot t) = xs t.castSucc := by
          intro t; dsimp only [idxRoot]
          simp [Fin.append, Fin.addCases, show t.val < kn + 1 by omega]; rfl
        refine ⟨?_, ?_⟩
        · intro t1 t2 heq
          by_contra hne
          have h := hinjR t1 t2
          simp only [hne, ↓reduceIte, DefPred.not, DefPred.eq, hrt_all] at h
          exact h heq
        · let z : Fin P → Fin n := fun j => Fin.append xs zs (idxZ j)
          refine ⟨z, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [z, idxZ]
            simp [Fin.append, Fin.addCases, Fin.last]
          · intro i j hij
            by_contra hne
            have h := hdist i j
            simp only [hne, ↓reduceIte, DefPred.not, DefPred.eq] at h
            exact h hij
          · intro j t
            have h := hdisj j t
            dsimp only [DefPred.not, DefPred.eq] at h
            rw [← hrt_all t]; exact h
          · intro j; exact hcyc j
          · intro t
            have h := hroot t
            rw [← hrt_all t]; exact h
      · rintro ⟨hinjR, z, hz0, hinj, hdisj, hcyc, hroot⟩
        let zs : Fin (P - 1) → Fin n := fun i => z ⟨i.val + 1, by omega⟩
        have happZ : ∀ j : Fin P, Fin.append xs zs (idxZ j) = z j := by
          intro j
          dsimp only [idxZ]
          by_cases hj0 : j.val = 0
          · have hj_eq : j = ⟨0, hP⟩ := Fin.ext hj0
            subst hj_eq
            simp [Fin.append, Fin.addCases, Fin.last, hz0]
          · simp [Fin.append, Fin.addCases, show ¬ (kn + j.val < kn + 1) by omega,
              zs, show kn + j.val - (kn + 1) + 1 = j.val by omega]
        have happR : ∀ t : Fin kn, Fin.append xs zs (idxRoot t) = xs t.castSucc := by
          intro t
          dsimp only [idxRoot]
          simp [Fin.append, Fin.addCases, show t.val < kn + 1 by omega]
          rfl
        refine ⟨zs, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
        · intro t1 t2
          by_cases ht : t1 = t2
          · simp [ht, DefPred.eq]
          · simp only [ht, ↓reduceIte, DefPred.not, DefPred.eq, happR]
            exact fun h => ht (hinjR h)
        · intro i j
          by_cases hij : i = j
          · simp [hij, DefPred.eq]
          · simp only [hij, ↓reduceIte, DefPred.not, DefPred.eq, happZ]
            exact fun h => hij (hinj h)
        · intro j t
          simp only [DefPred.not, DefPred.eq, happZ, happR]
          exact hdisj j t
        · intro j
          simp only [DefPred.adj, happZ]
          exact hcyc j
        · intro t
          simp only [DefPred.adj, happZ, happR]
          exact hroot t)

lemma evalNbhd_nbhdPredH2 {p q n : ℕ} (hp : 2 ≤ p) (G : SimpleGraph (Fin n))
    (X : Fin (3 * (q - p)) → Fin n) (z0 : Fin n) :
    evalNbhd (nbhdPredH2 p q hp) G X z0 ↔
      Function.Injective X ∧
      ∃ z : Fin (3 * p) → Fin n,
        z ⟨0, by omega⟩ = z0 ∧
        Function.Injective z ∧
        (∀ j : Fin (3 * p), ∀ t : Fin (3 * (q - p)), z j ≠ X t) ∧
        (∀ j : Fin (3 * p), G.Adj (z j) (z (cycNext (by omega : 0 < 3 * p) j))) ∧
        (∀ t : Fin (3 * (q - p)),
          G.Adj (X t) (z (rootHostH2 (3 * p) (3 * q) (by omega) ⟨t.val, by omega⟩))) := by
  dsimp only [evalNbhd, nbhdPredH2, DefPred.ofEquiv]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]

end ShelahSpencerZeroOneLaw.H2Balanced
