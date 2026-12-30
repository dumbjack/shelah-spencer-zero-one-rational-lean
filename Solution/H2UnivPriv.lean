module

public import Mathlib
public import Solution.ProbBounds
public import Solution.H1
public import Solution.H2UnivSpec
public import Solution.H2UnivGlobal

/-!
# Per-Family Private Witness Lower Bounds for `H2` Universality

For a fixed injective root tuple `r` and family `F` of at most `M` non-diagonal pairs disjoint
from `range r`, proves that under `GlobalGood` (`GoodMaxDeg ∧ GoodAllLayers`), the private
witness sets `privB` (branch layers `0..tx`) and `privT` (trunk layers `0..st`, with the final
layer `st` additionally disjoint from `VsetH2`) each have size at least `c * n^{beta / q}`
with failure probability exponentially small in `n^{1/q}`.
-/

@[expose] public section

open Filter MeasureTheory Finset unitInterval
open scoped Classical

namespace ShelahSpencerZeroOneLaw.H2UnivPriv

open ShelahSpencerZeroOneLaw.H1
open ShelahSpencerZeroOneLaw.H2UnivSpec
open ShelahSpencerZeroOneLaw.H2UnivGlobal

/-! ## Part 1: Uniform Cardinality & `CleanW` Bounds -/

/-- Uniform constant bounding `|allUsedBF j|` and `|allUsedTF k|` in units of `n^{(p-1)/q}`. -/
noncomputable def Cused (p q M : ℕ) : ℝ :=
  (krH2 p q : ℝ) + 2 * (M : ℝ) +
    2 * (M : ℝ) * ((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) +
    (M : ℝ) * (st p q : ℝ) * CT p q (st p q)

lemma Cused_pos {p q M : ℕ} (hM : 1 ≤ M) : 0 < Cused p q M := by
  unfold Cused
  have hM' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hCB := CB_pos (tx p q)
  have hCT := CT_pos p q (st p q)
  positivity

lemma mem_allUsedTF_iff {p q n : ℕ} (r : Fin (krH2 p q) → Fin n)
    (F : Finset (Sym2 (Fin n))) (E : Finset (Sym2 (Fin n))) (k : ℕ) (v : Fin n) :
    v ∈ allUsedTF p q n r F E k ↔
      v ∈ allUsedBF p q n r F E (tx p q + 1) ∨
        ∃ e ∈ F, ∃ m < k, v ∈ trunkSetSym2 p q n r e E m := by
  cases k with
  | zero => simp [allUsedTF]
  | succ k' =>
      simp only [allUsedTF, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]

lemma card_allUsedBF_le {p q n M : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p q) (hn : 1 ≤ n)
    (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (F : Finset (Sym2 (Fin n))) (hFM : F.card ≤ M) (hFr : ∀ e ∈ F, ∀ i, r i ∉ e)
    (E : Finset (Sym2 (Fin n))) (hGood : GoodAllLayers p q n E)
    (j : ℕ) (hj : j ≤ tx p q + 1) :
    ((allUsedBF p q n r F E j).card : ℝ) ≤
      Cused p q M * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by
  have h1_le_nr : (1 : ℝ) ≤ (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hn) (div_nonneg (by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith) (Nat.cast_nonneg q))
  have hsupp_le : ((suppVertsF r F).card : ℝ) ≤ (krH2 p q : ℝ) + 2 * (M : ℝ) := by
    have h := card_suppVertsF_le r F
    have h' : (suppVertsF r F).card ≤ krH2 p q + 2 * M := h.trans (by omega)
    exact_mod_cast h'
  cases j with
  | zero =>
      simp only [allUsedBF]
      have hCT_nn : 0 ≤ (M : ℝ) * (st p q : ℝ) * CT p q (st p q) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (CT_pos _ _ _).le
      have hCB_nn : 0 ≤ 2 * (M : ℝ) * ((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (CB_pos _).le
      have hC_ge : (krH2 p q : ℝ) + 2 * (M : ℝ) ≤ Cused p q M := by unfold Cused; linarith
      calc ((suppVertsF r F).card : ℝ)
        _ ≤ ((krH2 p q : ℝ) + 2 * (M : ℝ)) * 1 := by linarith
        _ ≤ Cused p q M * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) :=
            mul_le_mul hC_ge h1_le_nr (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (krH2 p q), Nat.cast_nonneg (α := ℝ) M])
  | succ j' =>
      simp only [allUsedBF]
      have hcard_u : ((suppVertsF r F ∪ (endVertsF F).biUnion (fun z =>
          (Finset.range (j' + 1)).biUnion (fun m => layerBSet p q n r z E m))).card : ℝ) ≤
          ((suppVertsF r F).card : ℝ) +
            ∑ z ∈ endVertsF F, ∑ m ∈ Finset.range (j' + 1), ((layerBSet p q n r z E m).card : ℝ) := by
        have h1 : (suppVertsF r F ∪ (endVertsF F).biUnion (fun z =>
            (Finset.range (j' + 1)).biUnion (fun m => layerBSet p q n r z E m))).card ≤
            (suppVertsF r F).card +
              ((endVertsF F).biUnion (fun z => (Finset.range (j' + 1)).biUnion (fun m => layerBSet p q n r z E m))).card :=
          Finset.card_union_le _ _
        have h2 : ((endVertsF F).biUnion (fun z => (Finset.range (j' + 1)).biUnion (fun m => layerBSet p q n r z E m))).card ≤
            ∑ z ∈ endVertsF F, ((Finset.range (j' + 1)).biUnion (fun m => layerBSet p q n r z E m)).card :=
          Finset.card_biUnion_le
        have h3 : ∀ z ∈ endVertsF F,
            ((Finset.range (j' + 1)).biUnion (fun m => layerBSet p q n r z E m)).card ≤
              ∑ m ∈ Finset.range (j' + 1), (layerBSet p q n r z E m).card :=
          fun _ _ => Finset.card_biUnion_le
        have hnat := h1.trans (Nat.add_le_add_left (h2.trans (Finset.sum_le_sum h3)) _)
        exact_mod_cast hnat
      have hsum_le : ∑ z ∈ endVertsF F, ∑ m ∈ Finset.range (j' + 1), ((layerBSet p q n r z E m).card : ℝ) ≤
          2 * (M : ℝ) * ((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by
        have heach : ∀ z ∈ endVertsF F,
            ∑ m ∈ Finset.range (j' + 1), ((layerBSet p q n r z E m).card : ℝ) ≤
              ((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by
          intro z hz
          have hz_notr : ∀ i, r i ≠ z := by
            intro i heq
            rcases Finset.mem_biUnion.mp hz with ⟨e, heF, hze⟩
            exact hFr e heF i (heq ▸ (Finset.mem_filter.mp hze).2)
          have hGB := hGood.1 r hr z hz_notr
          calc ∑ m ∈ Finset.range (j' + 1), ((layerBSet p q n r z E m).card : ℝ)
            _ ≤ ∑ _m ∈ Finset.range (j' + 1), CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hm_lt : m < j' + 1 := Finset.mem_range.mp hm
                have hm_le : m ≤ tx p q := by omega
                have h1 := hGB m hm_le
                have hCB_le : CB m ≤ CB (tx p q) := by
                  unfold CB; exact pow_le_pow_right₀ (by norm_num) (by omega)
                have hbeta_le : (betaB p q m : ℝ) ≤ (p : ℝ) - 1 := by
                  have hlt : m < p - 1 := lt_of_le_of_lt hm_le (tx_lt hp hcop)
                  have hb := (betaB_bounds hp hcop hlt).2
                  have hnat : betaB p q m + 1 ≤ p := by omega
                  have hr' : ((betaB p q m + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnat
                  push_cast at hr'; linarith
                have hrpow_le : (n : ℝ) ^ ((betaB p q m : ℝ) / (q : ℝ)) ≤
                    (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
                    (div_le_div_of_nonneg_right hbeta_le (Nat.cast_nonneg q))
                exact h1.trans (mul_le_mul hCB_le hrpow_le (by positivity) (CB_pos _).le)
            _ = ((j' + 1 : ℕ) : ℝ) * (CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ))) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ ((tx p q + 1 : ℕ) : ℝ) * (CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ))) := by
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (CB_pos _).le (by positivity))
                exact_mod_cast hj
            _ = ((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by ring
        calc ∑ z ∈ endVertsF F, ∑ m ∈ Finset.range (j' + 1), ((layerBSet p q n r z E m).card : ℝ)
          _ ≤ ∑ _z ∈ endVertsF F, ((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) :=
              Finset.sum_le_sum heach
          _ = ((endVertsF F).card : ℝ) * (((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (M : ℝ)) * (((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (CB_pos _).le) (by positivity))
              have h := (card_endVertsF_le F).trans (by omega : 2 * F.card ≤ 2 * M)
              exact_mod_cast h
          _ = 2 * (M : ℝ) * ((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by ring
      have hCT_nn : 0 ≤ (M : ℝ) * (st p q : ℝ) * CT p q (st p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (CT_pos _ _ _).le) (by positivity)
      have hsupp_nr : ((suppVertsF r F).card : ℝ) ≤ ((krH2 p q : ℝ) + 2 * (M : ℝ)) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by
        calc ((suppVertsF r F).card : ℝ)
          _ ≤ ((krH2 p q : ℝ) + 2 * (M : ℝ)) * 1 := by linarith
          _ ≤ ((krH2 p q : ℝ) + 2 * (M : ℝ)) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) :=
              mul_le_mul_of_nonneg_left h1_le_nr (by positivity)
      unfold Cused
      linarith

lemma card_allUsedTF_le {p q n M : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q) (hn : 1 ≤ n)
    (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (F : Finset (Sym2 (Fin n))) (hFM : F.card ≤ M) (hFdiag : ∀ e ∈ F, ¬ e.IsDiag)
    (hFr : ∀ e ∈ F, ∀ i, r i ∉ e)
    (E : Finset (Sym2 (Fin n))) (hGood : GoodAllLayers p q n E)
    (k : ℕ) (hk : k ≤ st p q) :
    ((allUsedTF p q n r F E k).card : ℝ) ≤
      Cused p q M * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by
  have h1_le_nr : (1 : ℝ) ≤ (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hn) (div_nonneg (by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith) (Nat.cast_nonneg q))
  cases k with
  | zero =>
      simp only [allUsedTF]
      exact card_allUsedBF_le hp hcop hn r hr F hFM hFr E hGood (tx p q + 1) le_rfl
  | succ k' =>
      simp only [allUsedTF]
      -- Bound `allUsedBF (tx + 1)` without the `CT` term, then add `CT` term
      have hB_le : ((allUsedBF p q n r F E (tx p q + 1)).card : ℝ) ≤
          ((krH2 p q : ℝ) + 2 * (M : ℝ) + 2 * (M : ℝ) * ((tx p q + 1 : ℕ) : ℝ) * CB (tx p q)) *
            (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by
        simp only [allUsedBF]
        have hsupp_le : ((suppVertsF r F).card : ℝ) ≤ (krH2 p q : ℝ) + 2 * (M : ℝ) := by
          have h := (card_suppVertsF_le r F).trans (by omega : krH2 p q + 2 * F.card ≤ krH2 p q + 2 * M)
          exact_mod_cast h
        have hcard_u : ((suppVertsF r F ∪ (endVertsF F).biUnion (fun z =>
            (Finset.range (tx p q + 1)).biUnion (fun m => layerBSet p q n r z E m))).card : ℝ) ≤
            ((suppVertsF r F).card : ℝ) +
              ∑ z ∈ endVertsF F, ∑ m ∈ Finset.range (tx p q + 1), ((layerBSet p q n r z E m).card : ℝ) := by
          have h1 := Finset.card_union_le (suppVertsF r F)
            ((endVertsF F).biUnion (fun z => (Finset.range (tx p q + 1)).biUnion (fun m => layerBSet p q n r z E m)))
          have h2 : ((endVertsF F).biUnion (fun z => (Finset.range (tx p q + 1)).biUnion (fun m => layerBSet p q n r z E m))).card ≤
              ∑ z ∈ endVertsF F, ((Finset.range (tx p q + 1)).biUnion (fun m => layerBSet p q n r z E m)).card :=
            Finset.card_biUnion_le
          have h3 : ∀ z ∈ endVertsF F,
              ((Finset.range (tx p q + 1)).biUnion (fun m => layerBSet p q n r z E m)).card ≤
                ∑ m ∈ Finset.range (tx p q + 1), (layerBSet p q n r z E m).card :=
            fun _ _ => Finset.card_biUnion_le
          exact_mod_cast h1.trans (Nat.add_le_add_left (h2.trans (Finset.sum_le_sum h3)) _)
        have hsum_le : ∑ z ∈ endVertsF F, ∑ m ∈ Finset.range (tx p q + 1), ((layerBSet p q n r z E m).card : ℝ) ≤
            2 * (M : ℝ) * ((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by
          have heach : ∀ z ∈ endVertsF F,
              ∑ m ∈ Finset.range (tx p q + 1), ((layerBSet p q n r z E m).card : ℝ) ≤
                ((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by
            intro z hz
            have hz_notr : ∀ i, r i ≠ z := by
              intro i heq
              rcases Finset.mem_biUnion.mp hz with ⟨e, heF, hze⟩
              exact hFr e heF i (heq ▸ (Finset.mem_filter.mp hze).2)
            have hGB := hGood.1 r hr z hz_notr
            calc ∑ m ∈ Finset.range (tx p q + 1), ((layerBSet p q n r z E m).card : ℝ)
              _ ≤ ∑ _m ∈ Finset.range (tx p q + 1), CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by
                  refine Finset.sum_le_sum fun m hm => ?_
                  have hm_le : m ≤ tx p q := by have := Finset.mem_range.mp hm; omega
                  have hCB_le : CB m ≤ CB (tx p q) := by
                    unfold CB; exact pow_le_pow_right₀ (by norm_num) (by omega)
                  have hbeta_le : (betaB p q m : ℝ) ≤ (p : ℝ) - 1 := by
                    have hlt : m < p - 1 := lt_of_le_of_lt hm_le (tx_lt hp hcop)
                    have hb := (betaB_bounds hp hcop hlt).2
                    have hnat : betaB p q m + 1 ≤ p := by omega
                    have hr' : ((betaB p q m + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnat
                    push_cast at hr'; linarith
                  exact (hGB m hm_le).trans (mul_le_mul hCB_le
                    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
                      (div_le_div_of_nonneg_right hbeta_le (Nat.cast_nonneg q)))
                    (by positivity) (CB_pos _).le)
              _ = ((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          calc ∑ z ∈ endVertsF F, ∑ m ∈ Finset.range (tx p q + 1), ((layerBSet p q n r z E m).card : ℝ)
            _ ≤ ∑ _z ∈ endVertsF F, ((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) :=
                Finset.sum_le_sum heach
            _ = ((endVertsF F).card : ℝ) * (((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * (M : ℝ)) * (((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ))) := by
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (CB_pos _).le) (by positivity))
                exact_mod_cast (card_endVertsF_le F).trans (by omega : 2 * F.card ≤ 2 * M)
            _ = 2 * (M : ℝ) * ((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by ring
        have hsupp_nr : ((suppVertsF r F).card : ℝ) ≤ ((krH2 p q : ℝ) + 2 * (M : ℝ)) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by
          calc ((suppVertsF r F).card : ℝ)
            _ ≤ ((krH2 p q : ℝ) + 2 * (M : ℝ)) * 1 := by linarith
            _ ≤ ((krH2 p q : ℝ) + 2 * (M : ℝ)) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) :=
                mul_le_mul_of_nonneg_left h1_le_nr (by positivity)
        linarith
      have hcard_u : ((allUsedBF p q n r F E (tx p q + 1) ∪
          F.biUnion (fun e => (Finset.range (k' + 1)).biUnion (fun m => trunkSetSym2 p q n r e E m))).card : ℝ) ≤
          ((allUsedBF p q n r F E (tx p q + 1)).card : ℝ) +
            ∑ e ∈ F, ∑ m ∈ Finset.range (k' + 1), ((trunkSetSym2 p q n r e E m).card : ℝ) := by
        have h1 := Finset.card_union_le (allUsedBF p q n r F E (tx p q + 1))
          (F.biUnion (fun e => (Finset.range (k' + 1)).biUnion (fun m => trunkSetSym2 p q n r e E m)))
        have h2 : (F.biUnion (fun e => (Finset.range (k' + 1)).biUnion (fun m => trunkSetSym2 p q n r e E m))).card ≤
            ∑ e ∈ F, ((Finset.range (k' + 1)).biUnion (fun m => trunkSetSym2 p q n r e E m)).card :=
          Finset.card_biUnion_le
        have h3 : ∀ e ∈ F,
            ((Finset.range (k' + 1)).biUnion (fun m => trunkSetSym2 p q n r e E m)).card ≤
              ∑ m ∈ Finset.range (k' + 1), (trunkSetSym2 p q n r e E m).card :=
          fun _ _ => Finset.card_biUnion_le
        exact_mod_cast h1.trans (Nat.add_le_add_left (h2.trans (Finset.sum_le_sum h3)) _)
      have hT_le : ∑ e ∈ F, ∑ m ∈ Finset.range (k' + 1), ((trunkSetSym2 p q n r e E m).card : ℝ) ≤
          (M : ℝ) * (st p q : ℝ) * CT p q (st p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by
        have heach : ∀ e ∈ F,
            ∑ m ∈ Finset.range (k' + 1), ((trunkSetSym2 p q n r e E m).card : ℝ) ≤
              (st p q : ℝ) * CT p q (st p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            have hxy : x ≠ y := fun h => hFdiag s(x, y) he (Sym2.mk_isDiag_iff.mpr h)
            have hx : ∀ i, r i ≠ x := fun i h => hFr s(x, y) he i (h ▸ Sym2.mem_mk_left x y)
            have hy : ∀ i, r i ≠ y := fun i h => hFr s(x, y) he i (h ▸ Sym2.mem_mk_right x y)
            have hGT := hGood.2 r hr x y hxy hx hy
            calc ∑ m ∈ Finset.range (k' + 1), ((trunkSetSym2 p q n r s(x, y) E m).card : ℝ)
              _ ≤ ∑ _m ∈ Finset.range (k' + 1), CT p q (st p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by
                  refine Finset.sum_le_sum fun m hm => ?_
                  simp only [trunkSetSym2_mk]
                  have hm_lt : m < st p q := by have := Finset.mem_range.mp hm; omega
                  have hCT_le : CT p q m ≤ CT p q (st p q) := by
                    unfold CT; exact pow_le_pow_right₀ (by norm_num) (by omega)
                  have hbeta_le : (betaT p q m : ℝ) ≤ (p : ℝ) - 1 := by
                    have hb := betaT_lt_p_of_lt_st hp hpq hcop hm_lt
                    have hnat : betaT p q m + 1 ≤ p := by omega
                    have hr' : ((betaT p q m + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnat
                    push_cast at hr'; linarith
                  exact (hGT m (by omega)).trans (mul_le_mul hCT_le
                    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
                      (div_le_div_of_nonneg_right hbeta_le (Nat.cast_nonneg q)))
                    (by positivity) (CT_pos _ _ _).le)
              _ = ((k' + 1 : ℕ) : ℝ) * (CT p q (st p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ))) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              _ ≤ (st p q : ℝ) * (CT p q (st p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ))) := by
                  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (CT_pos _ _ _).le (by positivity))
                  exact_mod_cast hk
              _ = (st p q : ℝ) * CT p q (st p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by ring
        calc ∑ e ∈ F, ∑ m ∈ Finset.range (k' + 1), ((trunkSetSym2 p q n r e E m).card : ℝ)
          _ ≤ ∑ _e ∈ F, (st p q : ℝ) * CT p q (st p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) :=
              Finset.sum_le_sum heach
          _ = (F.card : ℝ) * ((st p q : ℝ) * CT p q (st p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (M : ℝ) * ((st p q : ℝ) * CT p q (st p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ))) := by
              refine mul_le_mul_of_nonneg_right (by exact_mod_cast hFM)
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (CT_pos _ _ _).le) (by positivity))
          _ = (M : ℝ) * (st p q : ℝ) * CT p q (st p q) * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) := by ring
      unfold Cused; linarith

/-- `CleanW` cardinality lower bound: given `S ⊆ Fin n` with `|S| ≤ Cused * n^{(p-1)/q}`,
an extra forbidden set `X` with `|X| ≤ n / 4`, and `GoodMaxDeg`, the set of vertices
`w ∉ S ∪ X` having no edge in `E` to `S` has size at least `n / 2` (when `20 * Cused ≤ n^{1/q}`). -/
lemma card_cleanW_ge {p q n M : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hn : 1 ≤ n)
    (E : Finset (Sym2 (Fin n))) (hMaxDeg : GoodMaxDeg p q n E)
    (S X : Finset (Fin n)) (hS : (S.card : ℝ) ≤ Cused p q M * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)))
    (hX : (X.card : ℝ) ≤ (n : ℝ) / 4)
    (hbig : 20 * Cused p q M ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :
    (n : ℝ) / 2 ≤
      (((Finset.univ \ (S ∪ X)).filter (fun w => ∀ u ∈ S, s(w, u) ∉ E)).card : ℝ) := by
  let bad := S ∪ X ∪ S.biUnion (fun u => Finset.univ.filter (fun w => s(u, w) ∈ E))
  have hsub : Finset.univ \ bad ⊆
      (Finset.univ \ (S ∪ X)).filter (fun w => ∀ u ∈ S, s(w, u) ∉ E) := by
    intro w hw
    have hnot : w ∉ bad := (Finset.mem_sdiff.mp hw).2
    rw [Finset.mem_filter, Finset.mem_sdiff]
    refine ⟨⟨Finset.mem_univ w, fun h => hnot (Finset.mem_union_left _ h)⟩, fun u hu hwu => ?_⟩
    apply hnot
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩)
    rwa [Sym2.eq_swap]
  have hbad_card : (bad.card : ℝ) ≤ (n : ℝ) / 2 := by
    have h1 : (bad.card : ℝ) ≤ (S.card : ℝ) + (X.card : ℝ) +
        ∑ u ∈ S, ((Finset.univ.filter (fun w => s(u, w) ∈ E)).card : ℝ) := by
      have ha : bad.card ≤ (S ∪ X).card + (S.biUnion (fun u => Finset.univ.filter (fun w => s(u, w) ∈ E))).card :=
        Finset.card_union_le _ _
      have hb : (S ∪ X).card ≤ S.card + X.card := Finset.card_union_le _ _
      have hc : (S.biUnion (fun u => Finset.univ.filter (fun w => s(u, w) ∈ E))).card ≤
          ∑ u ∈ S, (Finset.univ.filter (fun w => s(u, w) ∈ E)).card := Finset.card_biUnion_le
      exact_mod_cast ha.trans (Nat.add_le_add hb hc)
    have h2 : ∑ u ∈ S, ((Finset.univ.filter (fun w => s(u, w) ∈ E)).card : ℝ) ≤
        (S.card : ℝ) * (4 * (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ))) := by
      calc ∑ u ∈ S, ((Finset.univ.filter (fun w => s(u, w) ∈ E)).card : ℝ)
        _ ≤ ∑ _u ∈ S, 4 * (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)) :=
            Finset.sum_le_sum fun u _ => hMaxDeg u
        _ = (S.card : ℝ) * (4 * (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have h1_le_nr : (1 : ℝ) ≤ (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hn) (div_nonneg (by
        have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
        linarith) (Nat.cast_nonneg q))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hprod_nr : (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) *
        (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      have hexp : ((p : ℝ) - 1) / (q : ℝ) + ((q : ℝ) - (p : ℝ)) / (q : ℝ) + 1 / (q : ℝ) = 1 := by
        field_simp; ring
      rw [hexp, Real.rpow_one]
    have hS_term : (S.card : ℝ) * (1 + 4 * (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ))) ≤ (n : ℝ) / 4 := by
      have h5 : 1 + 4 * (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)) ≤
          5 * (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)) := by linarith
      have hSC : (S.card : ℝ) * (5 * (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ))) ≤
          5 * Cused p q M * ((n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) *
            (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ))) := by
        have := mul_le_mul_of_nonneg_right hS (show 0 ≤ 5 * (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)) by positivity)
        linarith
      have h20 : 5 * Cused p q M ≤ (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by linarith
      have hfinal : 5 * Cused p q M * ((n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) *
          (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ))) ≤ (n : ℝ) / 4 := by
        calc _ ≤ ((1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) *
              ((n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) * (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ))) :=
              mul_le_mul_of_nonneg_right h20 (by positivity)
          _ = (1 : ℝ) / 4 * ((n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) *
              (n : ℝ) ^ (((q : ℝ) - (p : ℝ)) / (q : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by ring
          _ = (n : ℝ) / 4 := by rw [hprod_nr]; ring
      exact (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)).trans (hSC.trans hfinal)
    linarith
  have hdiff : (n : ℝ) - (bad.card : ℝ) ≤ ((Finset.univ \ bad).card : ℝ) := by
    have h1 : n ≤ (Finset.univ \ bad).card + bad.card := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) bad
      rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at this
      omega
    have h2 : (n : ℝ) ≤ ((Finset.univ \ bad).card : ℝ) + (bad.card : ℝ) := by exact_mod_cast h1
    linarith
  have hmono : ((Finset.univ \ bad).card : ℝ) ≤
      (((Finset.univ \ (S ∪ X)).filter (fun w => ∀ u ∈ S, s(w, u) ∉ E)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

/-! ## Part 2: Exact Single-Vertex Cylinder Lower Bounds -/

/-- Exact probability of `(∃ a ∈ A, s(w, a) ∈ E) ∧ (∀ b ∈ B, s(w, b) ∉ E) ∧ (∀ c ∈ R, s(w, c) ∈ E)`
for pairwise disjoint `A, B, R` not containing `w`. -/
lemma prob_hit_avoid_all {n : ℕ} (pr : I) (w : Fin n)
    (A B R : Finset (Fin n)) (hwA : w ∉ A) (hwB : w ∉ B) (hwR : w ∉ R)
    (hAB : Disjoint A B) (hAR : Disjoint A R) (hBR : Disjoint B R) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) |
        (∃ a ∈ A, s(w, a) ∈ edgeFinset n G) ∧
        (∀ b ∈ B, s(w, b) ∉ edgeFinset n G) ∧
        (∀ c ∈ R, s(w, c) ∈ edgeFinset n G)} =
      (1 - (1 - (pr : ℝ)) ^ A.card) * (1 - (pr : ℝ)) ^ B.card * (pr : ℝ) ^ R.card := by
  let UA := A.image (fun v => s(w, v))
  let UB := B.image (fun v => s(w, v))
  let UR := R.image (fun v => s(w, v))
  have hUA : UA ⊆ allEdges n := starEdges_subset_allEdges w A hwA
  have hUB : UB ⊆ allEdges n := starEdges_subset_allEdges w B hwB
  have hUR : UR ⊆ allEdges n := starEdges_subset_allEdges w R hwR
  have hdisj_star : ∀ {X Y : Finset (Fin n)}, w ∉ X → w ∉ Y → Disjoint X Y →
      Disjoint (X.image (fun v => s(w, v))) (Y.image (fun v => s(w, v))) := by
    intro X Y hwX hwY hXY
    rw [Finset.disjoint_left]
    intro e heX heY
    rcases Finset.mem_image.mp heX with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp heY with ⟨y, hy, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨_, h2⟩
    · exact Finset.disjoint_left.mp hXY hx hy
    · exact hwY (h2 ▸ hy)
  have hUAB : Disjoint UA UB := hdisj_star hwA hwB hAB
  have hUAR : Disjoint UA UR := hdisj_star hwA hwR hAR
  have hUBR : Disjoint UB UR := hdisj_star hwB hwR hBR
  have hset : {G : SimpleGraph (Fin n) |
      (∃ a ∈ A, s(w, a) ∈ edgeFinset n G) ∧
      (∀ b ∈ B, s(w, b) ∉ edgeFinset n G) ∧
      (∀ c ∈ R, s(w, c) ∈ edgeFinset n G)} =
      {G | (edgeFinset n G ∩ UA).Nonempty ∧
        (Disjoint (edgeFinset n G ∩ (UB ∪ UR)) UB ∧ UR ⊆ edgeFinset n G ∩ (UB ∪ UR))} := by
    ext G; simp only [Set.mem_ofPred_eq, Finset.Nonempty, Finset.mem_inter, UA, UB, UR,
      Finset.mem_image, Finset.disjoint_left, Finset.subset_iff, Finset.mem_union]
    constructor
    · rintro ⟨⟨a, ha, hwa⟩, hB, hR⟩
      refine ⟨⟨s(w, a), hwa, a, ha, rfl⟩, ?_, ?_⟩
      · rintro e ⟨heG, _⟩ ⟨b, hb, rfl⟩; exact hB b hb heG
      · rintro e ⟨c, hc, rfl⟩; exact ⟨hR c hc, Or.inr ⟨c, hc, rfl⟩⟩
    · rintro ⟨⟨e, heG, a, ha, rfl⟩, hB, hR⟩
      refine ⟨⟨a, ha, heG⟩, fun b hb hwb => ?_, fun c hc => ?_⟩
      · exact hB ⟨hwb, Or.inl ⟨b, hb, rfl⟩⟩ ⟨b, hb, rfl⟩
      · exact (hR ⟨c, hc, rfl⟩).1
  rw [hset]
  have hind := binomialRandom_real_indep_two n pr UA (UB ∪ UR) hUA
    (Finset.union_subset hUB hUR) (Finset.disjoint_union_right.mpr ⟨hUAB, hUAR⟩)
    (fun E => E.Nonempty) (fun E => Disjoint E UB ∧ UR ⊆ E)
  rw [hind]
  have h1 : (SimpleGraph.binomialRandom (Fin n) pr).real {G | (edgeFinset n G ∩ UA).Nonempty} =
      1 - (1 - (pr : ℝ)) ^ A.card := by
    have hcomp : {G : SimpleGraph (Fin n) | (edgeFinset n G ∩ UA).Nonempty} =
        ({G : SimpleGraph (Fin n) | Disjoint (edgeFinset n G) UA})ᶜ := by
      ext G; simp [Finset.disjoint_iff_inter_eq_empty, Finset.nonempty_iff_ne_empty]
    have h1_univ : (SimpleGraph.binomialRandom (Fin n) pr).real Set.univ = 1 := by
      simp [MeasureTheory.measureReal_def]
    rw [hcomp, MeasureTheory.measureReal_compl (Prob.measurableSet_of_fin n _), h1_univ,
      binomialRandom_real_no_edges n pr UA hUA, card_starEdges w A]
  have h2 : (SimpleGraph.binomialRandom (Fin n) pr).real
      {G | Disjoint (edgeFinset n G ∩ (UB ∪ UR)) UB ∧ UR ⊆ edgeFinset n G ∩ (UB ∪ UR)} =
      (1 - (pr : ℝ)) ^ B.card * (pr : ℝ) ^ R.card := by
    have hcyl : {G : SimpleGraph (Fin n) |
        Disjoint (edgeFinset n G ∩ (UB ∪ UR)) UB ∧ UR ⊆ edgeFinset n G ∩ (UB ∪ UR)} =
        {G | edgeFinset n G ∩ (UB ∪ UR) = UR} := by
      ext G; simp only [Set.mem_ofPred_eq]
      constructor
      · intro ⟨hd, hsub⟩
        refine Finset.Subset.antisymm ?_ hsub
        intro e he
        rcases Finset.mem_union.mp (Finset.mem_inter.mp he).2 with heB | heR
        · exact absurd heB (Finset.disjoint_left.mp hd he)
        · exact heR
      · intro heq; rw [heq]; exact ⟨hUBR.symm, Finset.Subset.rfl⟩
    rw [hcyl]
    have h := binomialRandom_real_edge_cylinder n pr (UB ∪ UR) UR
      (Finset.union_subset hUB hUR) Finset.subset_union_right
    have hcard : (UB ∪ UR).card - UR.card = B.card := by
      rw [Finset.card_union_of_disjoint hUBR, Nat.add_sub_cancel, card_starEdges w B]
    rw [hcard, card_starEdges w R] at h
    simpa [edgeFinset, mul_comm] using h
  rw [h1, h2]; ring

/-- Exact probability of `(∃ a ∈ A1, s(w, a) ∈ E) ∧ (∃ b ∈ A2, s(w, b) ∈ E) ∧ (∀ u ∈ B, s(w, u) ∉ E) ∧ (∀ c ∈ R, s(w, c) ∈ E)`
for pairwise disjoint `A1, A2, B, R` not containing `w`. -/
lemma prob_hit2_avoid_all {n : ℕ} (pr : I) (w : Fin n)
    (A1 A2 B R : Finset (Fin n)) (hw1 : w ∉ A1) (hw2 : w ∉ A2) (hwB : w ∉ B) (hwR : w ∉ R)
    (h12 : Disjoint A1 A2) (h1B : Disjoint A1 B) (h1R : Disjoint A1 R)
    (h2B : Disjoint A2 B) (h2R : Disjoint A2 R) (hBR : Disjoint B R) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) |
        (∃ a ∈ A1, s(w, a) ∈ edgeFinset n G) ∧
        (∃ b ∈ A2, s(w, b) ∈ edgeFinset n G) ∧
        (∀ u ∈ B, s(w, u) ∉ edgeFinset n G) ∧
        (∀ c ∈ R, s(w, c) ∈ edgeFinset n G)} =
      (1 - (1 - (pr : ℝ)) ^ A1.card) * (1 - (1 - (pr : ℝ)) ^ A2.card) *
        (1 - (pr : ℝ)) ^ B.card * (pr : ℝ) ^ R.card := by
  let U1 := A1.image (fun v => s(w, v))
  let U2 := (A2 ∪ B ∪ R).image (fun v => s(w, v))
  have hw2BR : w ∉ A2 ∪ B ∪ R := by simp [hw2, hwB, hwR]
  have hU1 : U1 ⊆ allEdges n := starEdges_subset_allEdges w A1 hw1
  have hU2 : U2 ⊆ allEdges n := starEdges_subset_allEdges w _ hw2BR
  have hdisj12 : Disjoint U1 U2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨y, hy, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨_, h2⟩
    · simp only [Finset.mem_union] at hy
      rcases hy with (h | h) | h
      · exact Finset.disjoint_left.mp h12 hx h
      · exact Finset.disjoint_left.mp h1B hx h
      · exact Finset.disjoint_left.mp h1R hx h
    · exact hw2BR (h2 ▸ hy)
  have hset : {G : SimpleGraph (Fin n) |
      (∃ a ∈ A1, s(w, a) ∈ edgeFinset n G) ∧
      (∃ b ∈ A2, s(w, b) ∈ edgeFinset n G) ∧
      (∀ u ∈ B, s(w, u) ∉ edgeFinset n G) ∧
      (∀ c ∈ R, s(w, c) ∈ edgeFinset n G)} =
      {G | (edgeFinset n G ∩ U1).Nonempty ∧
        ((∃ b ∈ A2, s(w, b) ∈ edgeFinset n G ∩ U2) ∧
         (∀ u ∈ B, s(w, u) ∉ edgeFinset n G ∩ U2) ∧
         (∀ c ∈ R, s(w, c) ∈ edgeFinset n G ∩ U2))} := by
    ext G; simp only [Set.mem_ofPred_eq, Finset.Nonempty, Finset.mem_inter, U1, U2, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, hwa⟩, ⟨b, hb, hwb⟩, hB, hR⟩
      refine ⟨⟨s(w, a), hwa, a, ha, rfl⟩,
        ⟨b, hb, hwb, b, Finset.mem_union_left _ (Finset.mem_union_left _ hb), rfl⟩,
        fun u hu ⟨hwu, _⟩ => hB u hu hwu,
        fun c hc => ⟨hR c hc, c, Finset.mem_union_right _ hc, rfl⟩⟩
    · rintro ⟨⟨e, heG, a, ha, rfl⟩, ⟨b, hb, hwb, _⟩, hB, hR⟩
      refine ⟨⟨a, ha, heG⟩, ⟨b, hb, hwb⟩,
        fun u hu hwu => hB u hu ⟨hwu, u, Finset.mem_union_left _ (Finset.mem_union_right _ hu), rfl⟩,
        fun c hc => (hR c hc).1⟩
  rw [hset]
  have hind := binomialRandom_real_indep_two n pr U1 U2 hU1 hU2 hdisj12
    (fun E => E.Nonempty)
    (fun E => (∃ b ∈ A2, s(w, b) ∈ E) ∧ (∀ u ∈ B, s(w, u) ∉ E) ∧ (∀ c ∈ R, s(w, c) ∈ E))
  rw [hind]
  have h1 : (SimpleGraph.binomialRandom (Fin n) pr).real {G | (edgeFinset n G ∩ U1).Nonempty} =
      1 - (1 - (pr : ℝ)) ^ A1.card := by
    have hcomp : {G : SimpleGraph (Fin n) | (edgeFinset n G ∩ U1).Nonempty} =
        ({G : SimpleGraph (Fin n) | Disjoint (edgeFinset n G) U1})ᶜ := by
      ext G; simp [Finset.disjoint_iff_inter_eq_empty, Finset.nonempty_iff_ne_empty]
    have h1_univ : (SimpleGraph.binomialRandom (Fin n) pr).real Set.univ = 1 := by
      simp [MeasureTheory.measureReal_def]
    rw [hcomp, MeasureTheory.measureReal_compl (Prob.measurableSet_of_fin n _), h1_univ,
      binomialRandom_real_no_edges n pr U1 hU1, card_starEdges w A1]
  have h2 : (SimpleGraph.binomialRandom (Fin n) pr).real
      {G | (∃ b ∈ A2, s(w, b) ∈ edgeFinset n G ∩ U2) ∧
           (∀ u ∈ B, s(w, u) ∉ edgeFinset n G ∩ U2) ∧
           (∀ c ∈ R, s(w, c) ∈ edgeFinset n G ∩ U2)} =
      (1 - (1 - (pr : ℝ)) ^ A2.card) * (1 - (pr : ℝ)) ^ B.card * (pr : ℝ) ^ R.card := by
    have heq : {G : SimpleGraph (Fin n) |
        (∃ b ∈ A2, s(w, b) ∈ edgeFinset n G ∩ U2) ∧
        (∀ u ∈ B, s(w, u) ∉ edgeFinset n G ∩ U2) ∧
        (∀ c ∈ R, s(w, c) ∈ edgeFinset n G ∩ U2)} =
        {G | (∃ b ∈ A2, s(w, b) ∈ edgeFinset n G) ∧
             (∀ u ∈ B, s(w, u) ∉ edgeFinset n G) ∧
             (∀ c ∈ R, s(w, c) ∈ edgeFinset n G)} := by
      ext G; simp only [Set.mem_ofPred_eq, Finset.mem_inter, U2, Finset.mem_image]
      refine and_congr ?_ (and_congr ?_ ?_)
      · exact exists_congr fun b => and_congr_right fun hb =>
          ⟨And.left, fun h => ⟨h, b, Finset.mem_union_left _ (Finset.mem_union_left _ hb), rfl⟩⟩
      · exact forall₂_congr fun u hu =>
          not_congr ⟨And.left, fun h => ⟨h, u, Finset.mem_union_left _ (Finset.mem_union_right _ hu), rfl⟩⟩
      · exact forall₂_congr fun c hc =>
          ⟨And.left, fun h => ⟨h, c, Finset.mem_union_right _ hc, rfl⟩⟩
    rw [heq]
    exact prob_hit_avoid_all pr w A2 B R hw2 hwB hwR h2B h2R hBR
  rw [h1, h2]; ring

/-! ## Part 3: Private Witness Definitions & Lower-Bound Constants -/

/-- Private branch witnesses of `z ∈ endVertsF F` at layer `j`:
vertices in `layerBSet r z E j \ allUsedBF r F E j` that lie in no other `layerBSet r z' E j`. -/
noncomputable def privB (p q n : ℕ) (r : Fin (krH2 p q) → Fin n)
    (F : Finset (Sym2 (Fin n))) (E : Finset (Sym2 (Fin n))) (z : Fin n) (j : ℕ) : Finset (Fin n) :=
  (layerBSet p q n r z E j \ allUsedBF p q n r F E j).filter fun w =>
    ∀ z' ∈ endVertsF F, z' ≠ z → w ∉ layerBSet p q n r z' E j

/-- Private trunk witnesses of `e ∈ F` at layer `k`:
vertices in `trunkSetSym2 r e E k \ allUsedTF r F E k` that lie in no other `trunkSetSym2 r e' E k`. -/
noncomputable def privT (p q n : ℕ) (r : Fin (krH2 p q) → Fin n)
    (F : Finset (Sym2 (Fin n))) (E : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (trunkSetSym2 p q n r e E k \ allUsedTF p q n r F E k).filter fun w =>
    ∀ e' ∈ F, e' ≠ e → w ∉ trunkSetSym2 p q n r e' E k

/-- Lower-bound constant for `privB` at branch layer `j`. -/
noncomputable def cB (j : ℕ) : ℝ := (1 : ℝ) / 8 * ((1 : ℝ) / 16) ^ j

/-- Lower-bound constant for `privT` at trunk layer `k`. -/
noncomputable def cT (p q k : ℕ) : ℝ := (cB (tx p q)) ^ 2 / 32 * ((1 : ℝ) / 16) ^ k

lemma cB_pos (j : ℕ) : 0 < cB j := by unfold cB; positivity
lemma cT_pos (p q k : ℕ) : 0 < cT p q k := by unfold cT; have := cB_pos (tx p q); positivity
lemma cB_le_one (j : ℕ) : cB j ≤ 1 / 8 := by
  unfold cB
  have h : ((1 : ℝ) / 16) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith
lemma cT_le_half (p q k : ℕ) : cT p q k ≤ 1 / 32 := by
  unfold cT
  have h1 : (cB (tx p q)) ^ 2 ≤ 1 := by
    have := cB_le_one (tx p q); have := cB_pos (tx p q); nlinarith
  have h2 : ((1 : ℝ) / 16) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

/-- Good private-branch event up to layer `j`. -/
noncomputable def GoodPrivB (p q n : ℕ) (r : Fin (krH2 p q) → Fin n)
    (F : Finset (Sym2 (Fin n))) (E : Finset (Sym2 (Fin n))) (j : ℕ) : Prop :=
  ∀ z ∈ endVertsF F, ∀ m ≤ j,
    cB m * (n : ℝ) ^ ((betaB p q m : ℝ) / (q : ℝ)) ≤ ((privB p q n r F E z m).card : ℝ)

/-- Good private-trunk event up to layer `k` (at `k = st`, also excluding `VsetH2`). -/
noncomputable def GoodPrivT (p q n : ℕ) (r : Fin (krH2 p q) → Fin n)
    (F : Finset (Sym2 (Fin n))) (E : Finset (Sym2 (Fin n))) (k : ℕ) : Prop :=
  ∀ e ∈ F, ∀ m ≤ k,
    cT p q m * (n : ℝ) ^ ((betaT p q m : ℝ) / (q : ℝ)) ≤
      (((privT p q n r F E e m) \ (if m = st p q then VsetH2 p q n else ∅)).card : ℝ)

/-! ## Part 4: `privB` Lower Bounds (Base `j = 0` and Step `j + 1`) -/

lemma prob_not_GoodPrivB_zero_le {p q n M : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (F : Finset (Sym2 (Fin n))) (hFM : F.card ≤ M) (hFr : ∀ e ∈ F, ∀ i, r i ∉ e)
    (hbig : 20 * Cused p q M ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) | ¬ GoodPrivB p q n r F (edgeFinset n G) 0} ≤
      2 * (M : ℝ) * Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
  have hsub : {G : SimpleGraph (Fin n) | ¬ GoodPrivB p q n r F (edgeFinset n G) 0} ⊆
      ⋃ z ∈ endVertsF F, {G | ((privB p q n r F (edgeFinset n G) z 0).card : ℝ) ≤
        cB 0 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ))} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, GoodPrivB, not_forall, not_le] at hG
    obtain ⟨z, hz, m, hm, hlt⟩ := hG
    have hm0 : m = 0 := by omega
    subst hm0
    exact Set.mem_biUnion hz (le_of_lt hlt)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le (endVertsF F) _).trans ?_)
  have heach : ∀ z ∈ endVertsF F,
      (SimpleGraph.binomialRandom (Fin n) pr).real
        {G | ((privB p q n r F (edgeFinset n G) z 0).card : ℝ) ≤
          cB 0 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ))} ≤
        Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
    intro z hz
    have hz_notr : ∀ i, r i ≠ z := by
      intro i heq
      rcases Finset.mem_biUnion.mp hz with ⟨e, heF, hze⟩
      exact hFr e heF i (heq ▸ (Finset.mem_filter.mp hze).2)
    let A : Finset (Fin n) := {z}
    let B : Finset (Fin n) := (endVertsF F).erase z
    let R : Finset (Fin n) := (slotB p q 0).image r
    let s : Finset (Fin n) := Finset.univ \ suppVertsF r F
    let U : Fin n → Finset (Sym2 (Fin n)) := fun w => (A ∪ B ∪ R).image (fun v => s(w, v))
    have hABR_sub : A ∪ B ∪ R ⊆ suppVertsF r F := by
      intro v hv
      simp only [Finset.mem_union, A, B, R, Finset.mem_singleton, Finset.mem_erase, Finset.mem_image] at hv
      rw [suppVertsF, Finset.mem_union]
      rcases hv with (rfl | ⟨_, hvF⟩) | ⟨i, _, rfl⟩
      · exact Or.inr (by rcases Finset.mem_biUnion.mp hz with ⟨e, heF, hze⟩; exact Finset.mem_biUnion.mpr ⟨e, heF, hze⟩)
      · exact Or.inr (by rcases Finset.mem_biUnion.mp hvF with ⟨e, heF, hve⟩; exact Finset.mem_biUnion.mpr ⟨e, heF, hve⟩)
      · exact Or.inl (Finset.mem_image_of_mem r (Finset.mem_univ i))
    have hU : ∀ w ∈ s, U w ⊆ allEdges n := fun w hw =>
      starEdges_subset_allEdges w _ (fun h => (Finset.mem_sdiff.mp hw).2 (hABR_sub h))
    have hdisj : (s : Set (Fin n)).PairwiseDisjoint U := by
      intro w1 hw1 w2 hw2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨v1, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨v2, hv2, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne h1.symm
      · exact (Finset.mem_sdiff.mp hw1).2 (h2 ▸ hABR_sub hv2)
    let P : Fin n → Finset (Sym2 (Fin n)) → Prop := fun w E =>
      (∃ a ∈ A, s(w, a) ∈ E) ∧ (∀ b ∈ B, s(w, b) ∉ E) ∧ (∀ c ∈ R, s(w, c) ∈ E)
    have hsub_ev : {G : SimpleGraph (Fin n) |
        ((privB p q n r F (edgeFinset n G) z 0).card : ℝ) ≤
          cB 0 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ))} ⊆
        {G | ((s.filter (fun w => P w (edgeFinset n G ∩ U w))).card : ℝ) ≤
          cB 0 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ))} := by
      intro G hG
      dsimp only [Set.mem_ofPred_eq] at hG ⊢
      refine le_trans ?_ hG
      have hsub_s : s.filter (fun w => P w (edgeFinset n G ∩ U w)) ⊆ privB p q n r F (edgeFinset n G) z 0 := by
        intro w hw
        obtain ⟨hws, ⟨a, haA, hwa⟩, hB, hR⟩ := Finset.mem_filter.mp hw
        have hwnot : w ∉ suppVertsF r F := (Finset.mem_sdiff.mp hws).2
        have ha_eq : a = z := Finset.mem_singleton.mp haA
        subst ha_eq
        rw [privB, Finset.mem_filter, Finset.mem_sdiff]
        refine ⟨⟨?_, by simpa [allUsedBF] using hwnot⟩, fun z' hz' hne hmem => ?_⟩
        · rw [layerBSet_zero_eq, Finset.mem_filter]
          refine ⟨Finset.mem_univ w, fun hbase => hwnot ?_, (Finset.mem_inter.mp hwa).1, fun i hi => ?_⟩
          · rcases Finset.mem_union.mp hbase with hr_m | hwz
            · exact Finset.mem_union_left _ hr_m
            · exact Finset.mem_union_right _ (by
                rw [Finset.mem_singleton.mp hwz]
                rcases Finset.mem_biUnion.mp hz with ⟨e, heF, hze⟩
                exact Finset.mem_biUnion.mpr ⟨e, heF, hze⟩)
          · exact (Finset.mem_inter.mp (hR (r i) (Finset.mem_image_of_mem r hi))).1
        · rw [layerBSet_zero_eq, Finset.mem_filter] at hmem
          have hz'B : z' ∈ B := Finset.mem_erase.mpr ⟨hne, hz'⟩
          exact hB z' hz'B (Finset.mem_inter.mpr ⟨hmem.2.2.1,
            Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_right _ hz'B))⟩)
      exact_mod_cast Finset.card_le_card hsub_s
    refine (measureReal_mono hsub_ev (measure_ne_top _ _)).trans ?_
    -- Compute lower bound on `∑ w ∈ s, P(w)`
    have hAB : Disjoint A B := by simp [A, B]
    have hAR : Disjoint A R := by
      rw [Finset.disjoint_left]; intro v hvA hvR
      rw [Finset.mem_singleton.mp hvA] at hvR
      rcases Finset.mem_image.mp hvR with ⟨i, _, hi⟩; exact hz_notr i hi
    have hBR : Disjoint B R := by
      rw [Finset.disjoint_left]; intro v hvB hvR
      rcases Finset.mem_image.mp hvR with ⟨i, _, rfl⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_erase.mp hvB).2 with ⟨e, heF, hve⟩
      exact hFr e heF i (Finset.mem_filter.mp hve).2
    have hR_card : R.card = dB p q 0 := by
      rw [Finset.card_image_of_injective _ hr, card_slotB (Nat.zero_le _)]
    have hB_pr : (B.card : ℝ) * (pr : ℝ) ≤ 1 / 2 := by
      have hB_le : (B.card : ℝ) ≤ 2 * (M : ℝ) := by
        have h := (Finset.card_le_card (Finset.erase_subset z (endVertsF F))).trans
          ((card_endVertsF_le F).trans (by omega : 2 * F.card ≤ 2 * M))
        exact_mod_cast h
      have h2M_le : 2 * (M : ℝ) ≤ Cused p q M := by
        unfold Cused
        have hCB := CB_pos (tx p q); have hCT := CT_pos p q (st p q)
        linarith [show (0 : ℝ) ≤ (krH2 p q : ℝ) by positivity,
          show (0 : ℝ) ≤ 2 * (M : ℝ) * ((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) by positivity,
          show (0 : ℝ) ≤ (M : ℝ) * (st p q : ℝ) * CT p q (st p q) by positivity]
      have hpr_le : (pr : ℝ) ≤ (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) := by
        rw [hpr]
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
        exact neg_le_neg (div_le_div_of_nonneg_right hp1 (Nat.cast_nonneg q))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hmul1 : (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) = 1 := by
        rw [← Real.rpow_add hn_pos]; simp
      calc (B.card : ℝ) * (pr : ℝ)
        _ ≤ Cused p q M * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) :=
            mul_le_mul (hB_le.trans h2M_le) hpr_le pr.2.1 (Cused_pos hM).le
        _ ≤ ((1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 1 / 20 := by rw [mul_assoc, hmul1, mul_one]
        _ ≤ 1 / 2 := by norm_num
    have hs_ge : (n : ℝ) / 2 ≤ (s.card : ℝ) := by
      have hsupp_le : ((suppVertsF r F).card : ℝ) ≤ (n : ℝ) / 2 := by
        have h1 : ((suppVertsF r F).card : ℝ) ≤ Cused p q M := by
          have h := (card_suppVertsF_le r F).trans (by omega : krH2 p q + 2 * F.card ≤ krH2 p q + 2 * M)
          have hr' : ((suppVertsF r F).card : ℝ) ≤ (krH2 p q : ℝ) + 2 * (M : ℝ) := by exact_mod_cast h
          unfold Cused; have hCB := CB_pos (tx p q); have hCT := CT_pos p q (st p q)
          linarith [show (0 : ℝ) ≤ 2 * (M : ℝ) * ((tx p q + 1 : ℕ) : ℝ) * CB (tx p q) by positivity,
            show (0 : ℝ) ≤ (M : ℝ) * (st p q : ℝ) * CT p q (st p q) by positivity]
        have hnq_le : (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤ (n : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
            ((div_le_one (by exact_mod_cast (by omega : 0 < q))).mpr (by exact_mod_cast (by omega : 1 ≤ q)))
        linarith
      have hdiff : (n : ℝ) - ((suppVertsF r F).card : ℝ) ≤ (s.card : ℝ) := by
        have h1 : n ≤ s.card + (suppVertsF r F).card := by
          have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) (suppVertsF r F)
          rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at this
          change s.card + (suppVertsF r F).card = n at this; omega
        have h2 : (n : ℝ) ≤ (s.card : ℝ) + ((suppVertsF r F).card : ℝ) := by exact_mod_cast h1
        linarith
      linarith
    have hsum : (1 : ℝ) / 4 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ)) ≤
        ∑ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real {G | P w (edgeFinset n G ∩ U w)} := by
      have heach_w : ∀ w ∈ s, (1 : ℝ) / 2 * (pr : ℝ) ^ (dB p q 0 + 1) ≤
          (SimpleGraph.binomialRandom (Fin n) pr).real {G | P w (edgeFinset n G ∩ U w)} := by
        intro w hw
        have hwA : w ∉ A := fun h => (Finset.mem_sdiff.mp hw).2 (hABR_sub (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
        have hwB : w ∉ B := fun h => (Finset.mem_sdiff.mp hw).2 (hABR_sub (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
        have hwR : w ∉ R := fun h => (Finset.mem_sdiff.mp hw).2 (hABR_sub (Finset.mem_union_right _ h))
        have hset_w : {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ U w)} =
            {G | (∃ a ∈ A, s(w, a) ∈ edgeFinset n G) ∧ (∀ b ∈ B, s(w, b) ∉ edgeFinset n G) ∧
              (∀ c ∈ R, s(w, c) ∈ edgeFinset n G)} := by
          ext G; simp only [Set.mem_ofPred_eq, P, Finset.mem_inter]
          refine and_congr ?_ (and_congr ?_ ?_)
          · exact exists_congr fun a => and_congr_right fun ha =>
              ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha))⟩⟩
          · exact forall₂_congr fun b hb =>
              not_congr ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_right _ hb))⟩⟩
          · exact forall₂_congr fun c hc =>
              ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_right _ hc)⟩⟩
        rw [hset_w, prob_hit_avoid_all pr w A B R hwA hwB hwR hAB hAR hBR, hR_card]
        have hA_c : A.card = 1 := Finset.card_singleton z
        rw [hA_c, pow_one, sub_sub_cancel]
        have hB_ge : (1 : ℝ) / 2 ≤ (1 - (pr : ℝ)) ^ B.card := by
          linarith [one_sub_pow_le_mul pr.2.1 pr.2.2 B.card]
        have hpow : (pr : ℝ) ^ (dB p q 0 + 1) = (pr : ℝ) * (pr : ℝ) ^ (dB p q 0) := by rw [pow_succ']
        rw [hpow]
        have h1 : (1 : ℝ) / 2 * (pr : ℝ) ≤ (pr : ℝ) * (1 - (pr : ℝ)) ^ B.card := by nlinarith [pr.2.1]
        have := mul_le_mul_of_nonneg_right h1 (pow_nonneg pr.2.1 (dB p q 0))
        linarith
      have hq_eq : ((q : ℝ) - ((dB p q 0 + 1 : ℕ) : ℝ) * (p : ℝ)) = (betaB p q 0 : ℝ) := by
        have hnat := betaB_zero_eq hp hpq
        have hr' : (betaB p q 0 : ℝ) + ((dB p q 0 + 1 : ℕ) : ℝ) * (p : ℝ) = (q : ℝ) := by exact_mod_cast hnat
        linarith
      calc (1 : ℝ) / 4 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ))
        _ = (n : ℝ) / 2 * ((1 : ℝ) / 2 * (pr : ℝ) ^ (dB p q 0 + 1)) := by
            have := n_mul_pr_pow (by omega) hn pr hpr (dB p q 0 + 1)
            rw [hq_eq] at this; linarith
        _ ≤ (s.card : ℝ) * ((1 : ℝ) / 2 * (pr : ℝ) ^ (dB p q 0 + 1)) :=
            mul_le_mul_of_nonneg_right hs_ge (mul_nonneg (by norm_num) (pow_nonneg pr.2.1 _))
        _ = ∑ _w ∈ s, (1 : ℝ) / 2 * (pr : ℝ) ^ (dB p q 0 + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real {G | P w (edgeFinset n G ∩ U w)} :=
            Finset.sum_le_sum heach_w
    have ha : cB 0 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ)) ≤
        (1 : ℝ) / 4 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ)) / 2 := by
      unfold cB; ring_nf; exact le_rfl
    have hc := chernoff_lower_half_mu n pr s U hU hdisj P
      (cB 0 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ)))
      ((1 : ℝ) / 4 * (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ))) hsum (by positivity) ha
    refine hc.trans (Real.exp_le_exp.mpr ?_)
    have hb1 : (1 : ℝ) ≤ (betaB p q 0 : ℝ) := by
      exact_mod_cast (betaB_bounds hp hcop (by omega : 0 < p - 1)).1
    have hmono : (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤ (n : ℝ) ^ ((betaB p q 0 : ℝ) / (q : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
        (div_le_div_of_nonneg_right hb1 (Nat.cast_nonneg q))
    have hcB_le : cB (tx p q) ≤ 1 / 8 := cB_le_one (tx p q)
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) ((1 : ℝ) / (q : ℝ))]
  calc ∑ z ∈ endVertsF F, _
    _ ≤ ∑ _z ∈ endVertsF F, Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :=
        Finset.sum_le_sum heach
    _ = ((endVertsF F).card : ℝ) * Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (M : ℝ) * Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        exact_mod_cast (card_endVertsF_le F).trans (by omega : 2 * F.card ≤ 2 * M)

lemma prob_not_GoodPrivB_step_le {p q n M : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hn : 1 ≤ n) (_hM : 1 ≤ M) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (F : Finset (Sym2 (Fin n))) (hFM : F.card ≤ M) (hFr : ∀ e ∈ F, ∀ i, r i ∉ e)
    (hbig : 20 * Cused p q M ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))
    (j : ℕ) (hj : j + 1 ≤ tx p q) (z : Fin n) (hz : z ∈ endVertsF F) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) |
        GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
        GoodPrivB p q n r F (edgeFinset n G) j ∧
        ((privB p q n r F (edgeFinset n G) z (j + 1)).card : ℝ) ≤
          cB (j + 1) * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ))} ≤
      Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
  let Ucut := cutBF p q n r F j
  let Good : Finset (Sym2 (Fin n)) → Prop := fun Hout =>
    GoodMaxDeg p q n Hout ∧
    ((allUsedBF p q n r F Hout (j + 1)).card : ℝ) ≤ Cused p q M * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) ∧
    GoodPrivB p q n r F Hout j
  let Bad : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop := fun Hout Hin =>
    ((privB p q n r F (Hout ∪ Hin) z (j + 1)).card : ℝ) ≤
      cB (j + 1) * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ))
  have hsub_top : {G : SimpleGraph (Fin n) |
      GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
      GoodPrivB p q n r F (edgeFinset n G) j ∧
      ((privB p q n r F (edgeFinset n G) z (j + 1)).card : ℝ) ≤
        cB (j + 1) * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ))} ⊆
      {G | Good (edgeFinset n G \ Ucut (edgeFinset n G)) ∧
        Bad (edgeFinset n G \ Ucut (edgeFinset n G)) (edgeFinset n G ∩ Ucut (edgeFinset n G))} := by
    intro G ⟨hMax, hAll, hPB, hcard⟩
    have hsplit : (edgeFinset n G \ Ucut (edgeFinset n G)) ∪ (edgeFinset n G ∩ Ucut (edgeFinset n G)) =
        edgeFinset n G := Finset.sdiff_union_inter _ _
    have hsc0 := (cutBF_selfConsistent r hr F hFr j (edgeFinset n G) ∅ (Finset.empty_subset _)).1
    have hlayer0 : ∀ z' ∈ endVertsF F, ∀ m ≤ j,
        layerBSet p q n r z' (edgeFinset n G \ Ucut (edgeFinset n G)) m =
          layerBSet p q n r z' (edgeFinset n G) m := fun z' hz' m hm => by
      have h := hsc0 z' hz' m hm; simpa using h
    have hallU0 : ∀ m ≤ j + 1,
        allUsedBF p q n r F (edgeFinset n G \ Ucut (edgeFinset n G)) m =
          allUsedBF p q n r F (edgeFinset n G) m := by
      intro m hm
      cases m with
      | zero => rfl
      | succ m' =>
          simp only [allUsedBF]; congr 1
          refine Finset.biUnion_congr rfl fun z' hz' => Finset.biUnion_congr rfl fun l hl => ?_
          exact hlayer0 z' hz' l (by have := Finset.mem_range.mp hl; omega)
    refine ⟨⟨fun v => ?_, ?_, fun z' hz' m hm => ?_⟩, by dsimp only [Bad]; rwa [hsplit]⟩
    · have hsub_f : (Finset.univ.filter fun w => s(v, w) ∈ edgeFinset n G \ Ucut (edgeFinset n G)) ⊆
          (Finset.univ.filter fun w => s(v, w) ∈ edgeFinset n G) :=
        fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).2).1⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub_f)).trans (hMax v)
    · rw [hallU0 (j + 1) le_rfl]
      exact card_allUsedBF_le hp hcop hn r hr F hFM hFr (edgeFinset n G) hAll (j + 1) (by omega)
    · have hpriv_eq : privB p q n r F (edgeFinset n G \ Ucut (edgeFinset n G)) z' m =
          privB p q n r F (edgeFinset n G) z' m := by
        unfold privB
        rw [hlayer0 z' hz' m hm, hallU0 m (by omega)]
        refine Finset.filter_congr fun w _ => forall₂_congr fun z2 hz2 => imp_congr_right fun _ => ?_
        rw [hlayer0 z2 hz2 m hm]
      rw [hpriv_eq]; exact hPB z' hz' m hm
  refine (measureReal_mono hsub_top (measure_ne_top _ _)).trans ?_
  refine binomialRandom_real_selfConsistent_cut_le n pr Ucut
    (fun E => crossCut_subset_allEdges n _ _)
    (fun E E' hE' => (cutBF_selfConsistent r hr F hFr j E E' hE').2)
    Good Bad (Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) (Real.exp_nonneg _) ?_
  intro E0 _ hdisj0 ⟨hMax0, hallU_card, hPB0⟩
  have hlayer_inv : ∀ E' ⊆ Ucut E0, ∀ z' ∈ endVertsF F, ∀ m ≤ j,
      layerBSet p q n r z' (E0 ∪ E') m = layerBSet p q n r z' E0 m := by
    intro E' hE' z' hz' m hm
    have h := (cutBF_selfConsistent r hr F hFr j E0 E' hE').1 z' hz' m hm
    rwa [Finset.sdiff_eq_self_of_disjoint hdisj0] at h
  have hallU_inv : ∀ E' ⊆ Ucut E0, ∀ m ≤ j + 1,
      allUsedBF p q n r F (E0 ∪ E') m = allUsedBF p q n r F E0 m := by
    intro E' hE' m hm
    cases m with
    | zero => rfl
    | succ m' =>
        simp only [allUsedBF]; congr 1
        refine Finset.biUnion_congr rfl fun z' hz' => Finset.biUnion_congr rfl fun l hl => ?_
        exact hlayer_inv E' hE' z' hz' l (by have := Finset.mem_range.mp hl; omega)
  -- Define `A`, `B`, `R`, and `s` (all determined by `E0`)
  set S_prev := allUsedBF p q n r F E0 j
  set S_cur := allUsedBF p q n r F E0 (j + 1)
  set A := privB p q n r F E0 z j
  set B := (S_cur \ S_prev) \ A
  set R := (slotB p q (j + 1)).image r
  set s := (Finset.univ \ S_cur).filter (fun w => ∀ u ∈ S_prev, s(w, u) ∉ E0)
  have hA_sub_front : A ⊆ S_cur \ S_prev := by
    intro v hv
    obtain ⟨hvL, hvNot⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1
    refine Finset.mem_sdiff.mpr ⟨?_, hvNot⟩
    rw [mem_allUsedBF_iff]
    exact Or.inr ⟨z, hz, j, by omega, hvL⟩
  have hABR_sub : A ∪ B ∪ R ⊆ S_cur := by
    intro v hv
    simp only [Finset.mem_union] at hv
    rcases hv with (hvA | hvB) | hvR
    · exact (Finset.mem_sdiff.mp (hA_sub_front hvA)).1
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvB).1).1
    · rcases Finset.mem_image.mp hvR with ⟨i, _, rfl⟩
      rw [mem_allUsedBF_iff]
      exact Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
  let U : Fin n → Finset (Sym2 (Fin n)) := fun w => (A ∪ B ∪ R).image (fun v => s(w, v))
  have hU_sub_cut : ∀ w ∈ s, U w ⊆ Ucut E0 := by
    intro w hw e he
    rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
    have hwS : w ∈ Finset.univ \ S_cur := (Finset.mem_filter.mp hw).1
    have hwv : w ≠ v := fun h => (Finset.mem_sdiff.mp hwS).2 (h ▸ hABR_sub hv)
    refine (mem_crossCut_iff hwv).mpr (Or.inl ⟨hwS, ?_⟩)
    simp only [Finset.mem_union] at hv ⊢
    rcases hv with (hvA | hvB) | hvR
    · exact Or.inl (hA_sub_front hvA)
    · exact Or.inl (Finset.mem_sdiff.mp hvB).1
    · exact Or.inr hvR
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
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1).1).2 (h2 ▸ hABR_sub hv2)
  let P : Fin n → Finset (Sym2 (Fin n)) → Prop := fun w E =>
    (∃ a ∈ A, s(w, a) ∈ E) ∧ (∀ b ∈ B, s(w, b) ∉ E) ∧ (∀ c ∈ R, s(w, c) ∈ E)
  have hsub_ev : {G : SimpleGraph (Fin n) | Bad E0 (edgeFinset n G ∩ Ucut E0)} ⊆
      {G | ((s.filter (fun w => P w (edgeFinset n G ∩ U w))).card : ℝ) ≤
        cB (j + 1) * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ))} := by
    intro G hG
    dsimp only [Bad, Set.mem_ofPred_eq] at hG
    refine le_trans ?_ hG
    have hsubI : edgeFinset n G ∩ Ucut E0 ⊆ Ucut E0 := Finset.inter_subset_right
    have hsub_s : s.filter (fun w => P w (edgeFinset n G ∩ U w)) ⊆
        privB p q n r F (E0 ∪ (edgeFinset n G ∩ Ucut E0)) z (j + 1) := by
      intro w hw
      obtain ⟨hws, ⟨a, haA, hwa⟩, hB, hR⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwS, hwClean⟩ := Finset.mem_filter.mp hws
      have hwnotS : w ∉ S_cur := (Finset.mem_sdiff.mp hwS).2
      rw [privB, Finset.mem_filter, Finset.mem_sdiff, hallU_inv _ hsubI (j + 1) le_rfl]
      refine ⟨⟨?_, hwnotS⟩, fun z' hz' hne hmem => ?_⟩
      · rw [layerBSet_succ_eq, Finset.mem_filter]
        refine ⟨Finset.mem_univ w, fun hused => hwnotS ?_, ?_, fun i hi => ?_⟩
        · rw [usedB1_eq_biUnion] at hused
          rw [mem_allUsedBF_iff]
          rcases Finset.mem_union.mp hused with hb1 | hbi
          · rcases Finset.mem_union.mp hb1 with hr_m | hwz
            · exact Or.inl (Finset.mem_union_left _ hr_m)
            · rw [Finset.mem_singleton.mp hwz]
              rcases Finset.mem_biUnion.mp hz with ⟨e, heF, hze⟩
              exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, heF, hze⟩))
          · rcases Finset.mem_biUnion.mp hbi with ⟨m, hm, hvm⟩
            exact Or.inr ⟨z, hz, m, Finset.mem_range.mp hm, by rwa [hlayer_inv _ hsubI z hz m (by have := Finset.mem_range.mp hm; omega)] at hvm⟩
        · refine ⟨a, ?_, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwa).1,
              hU_sub_cut w hws (Finset.mem_inter.mp hwa).2⟩)⟩
          rw [hlayer_inv _ hsubI z hz j le_rfl]
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp haA).1).1
        · have hri : r i ∈ R := Finset.mem_image_of_mem r hi
          have hmemI := hR (r i) hri
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hmemI).1,
            hU_sub_cut w hws (Finset.mem_inter.mp hmemI).2⟩)
      · rw [layerBSet_succ_eq, Finset.mem_filter] at hmem
        obtain ⟨_, _, ⟨b, hbL, hwb⟩, _⟩ := hmem
        rw [hlayer_inv _ hsubI z' hz' j le_rfl] at hbL
        by_cases hbPrev : b ∈ S_prev
        · rcases Finset.mem_union.mp hwb with hwb0 | hwbI
          · exact hwClean b hbPrev hwb0
          · -- `s(w, b) ∈ Ucut E0`, impossible since `b ∈ S_prev` and `b ∉ range r`
            have hb_notR : b ∉ R := by
              intro h; rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩
              exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r z' E0 j) hbL
                (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
            have hmemCut := (Finset.mem_inter.mp hwbI).2
            obtain ⟨u1, hu1, u2, hu2, heq⟩ := (Finset.mem_filter.mp hmemCut).2
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
            · rcases Finset.mem_union.mp hu2 with huF | huR
              · exact (Finset.mem_sdiff.mp huF).2 (h2 ▸ hbPrev)
              · exact hb_notR (h2 ▸ huR)
            · exact (Finset.mem_sdiff.mp hu1).2 (allUsedBF_mono p q n r F E0 (Nat.le_succ j) (h2 ▸ hbPrev))
        · have hbB : b ∈ B := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, hbPrev⟩, fun hbA => ?_⟩
            · rw [mem_allUsedBF_iff]; exact Or.inr ⟨z', hz', j, by omega, hbL⟩
            · exact (Finset.mem_filter.mp hbA).2 z' hz' hne hbL
          have hmemU : s(w, b) ∈ U w :=
            Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_right _ hbB))
          have hmemCut : s(w, b) ∈ Ucut E0 := hU_sub_cut w hws hmemU
          rcases Finset.mem_union.mp hwb with hwb0 | hwbI
          · exact Finset.disjoint_right.mp hdisj0 hmemCut hwb0
          · exact hB b hbB (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwbI).1, hmemU⟩)
    exact_mod_cast Finset.card_le_card hsub_s
  refine (measureReal_mono hsub_ev (measure_ne_top _ _)).trans ?_
  -- Disjointness of `A, B, R`
  have hAB : Disjoint A B := Finset.disjoint_sdiff
  have hR_sub_prev : R ⊆ S_prev := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    rw [mem_allUsedBF_iff]; exact Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
  have hAR : Disjoint A R := Finset.disjoint_left.mpr fun v hvA hvR =>
    (Finset.mem_sdiff.mp (hA_sub_front hvA)).2 (hR_sub_prev hvR)
  have hBR : Disjoint B R := Finset.disjoint_left.mpr fun v hvB hvR =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvB).1).2 (hR_sub_prev hvR)
  have hR_card : R.card = dB p q (j + 1) := by
    rw [Finset.card_image_of_injective _ hr, card_slotB hj]
  have hA_ge : cB j * (n : ℝ) ^ ((betaB p q j : ℝ) / (q : ℝ)) ≤ (A.card : ℝ) := hPB0 z hz j le_rfl
  -- Bound `|A| * pr ≤ 1/2` and `|B| * pr ≤ 1/2`
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hScur_pr : (S_cur.card : ℝ) * (pr : ℝ) ≤ 1 / 2 := by
    have hmul : (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) * (pr : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) := by
      rw [hpr, ← Real.rpow_add hn_pos]; congr 1; ring
    have hmul1 : (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) = 1 := by
      rw [← Real.rpow_add hn_pos]; simp
    calc (S_cur.card : ℝ) * (pr : ℝ)
      _ ≤ (Cused p q M * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ))) * (pr : ℝ) :=
          mul_le_mul_of_nonneg_right hallU_card pr.2.1
      _ = Cused p q M * ((n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) * (pr : ℝ)) := by ring
      _ = Cused p q M * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) := by rw [hmul]
      _ ≤ ((1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 20 := by rw [mul_assoc, hmul1, mul_one]
      _ ≤ 1 / 2 := by norm_num
  have hA_pr : (A.card : ℝ) * (pr : ℝ) ≤ 1 / 2 := by
    have hsubA : A ⊆ S_cur := fun v hv => (Finset.mem_sdiff.mp (hA_sub_front hv)).1
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsubA)) pr.2.1).trans hScur_pr
  have hB_pr : (B.card : ℝ) * (pr : ℝ) ≤ 1 / 2 := by
    have hsubB : B ⊆ S_cur := fun v hv => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsubB)) pr.2.1).trans hScur_pr
  -- Lower bound `|s| ≥ n / 2` via `card_cleanW_ge`
  have hs_ge : (n : ℝ) / 2 ≤ (s.card : ℝ) := by
    have hclean := card_cleanW_ge hp hpq hn E0 hMax0 S_cur ∅ hallU_card (by simp; positivity) hbig
    refine hclean.trans ?_
    have hsub_c : (Finset.univ \ (S_cur ∪ ∅)).filter (fun w => ∀ u ∈ S_cur, s(w, u) ∉ E0) ⊆ s := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
      rw [Finset.union_empty] at hw1
      exact Finset.mem_filter.mpr ⟨hw1, fun u hu => hw2 u (allUsedBF_mono p q n r F E0 (Nat.le_succ j) hu)⟩
    exact_mod_cast Finset.card_le_card hsub_c
  -- Sum lower bound `μ = (1/8) * cB j * n^{betaB (j+1) / q}`
  have hsum : cB j / 8 * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)) ≤
      ∑ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real {G | P w (edgeFinset n G ∩ U w)} := by
    have heach_w : ∀ w ∈ s, (1 : ℝ) / 4 * (A.card : ℝ) * (pr : ℝ) ^ (dB p q (j + 1) + 1) ≤
        (SimpleGraph.binomialRandom (Fin n) pr).real {G | P w (edgeFinset n G ∩ U w)} := by
      intro w hw
      have hwS : w ∉ S_cur := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
      have hwA : w ∉ A := fun h => hwS (hABR_sub (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hwB : w ∉ B := fun h => hwS (hABR_sub (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hwR : w ∉ R := fun h => hwS (hABR_sub (Finset.mem_union_right _ h))
      have hset_w : {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ U w)} =
          {G | (∃ a ∈ A, s(w, a) ∈ edgeFinset n G) ∧ (∀ b ∈ B, s(w, b) ∉ edgeFinset n G) ∧
            (∀ c ∈ R, s(w, c) ∈ edgeFinset n G)} := by
        ext G; simp only [Set.mem_ofPred_eq, P, Finset.mem_inter]
        refine and_congr ?_ (and_congr ?_ ?_)
        · exact exists_congr fun a => and_congr_right fun ha =>
            ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha))⟩⟩
        · exact forall₂_congr fun b hb =>
            not_congr ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_right _ hb))⟩⟩
        · exact forall₂_congr fun c hc =>
            ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_right _ hc)⟩⟩
      rw [hset_w, prob_hit_avoid_all pr w A B R hwA hwB hwR hAB hAR hBR, hR_card]
      have h1 : (A.card : ℝ) * (pr : ℝ) / 2 ≤ 1 - (1 - (pr : ℝ)) ^ A.card :=
        one_sub_pow_ge_half_mul pr.2.1 pr.2.2 A.card hA_pr
      have h2 : (1 : ℝ) / 2 ≤ (1 - (pr : ℝ)) ^ B.card := by
        linarith [one_sub_pow_le_mul pr.2.1 pr.2.2 B.card]
      have hpow : (pr : ℝ) ^ (dB p q (j + 1) + 1) = (pr : ℝ) * (pr : ℝ) ^ (dB p q (j + 1)) := by rw [pow_succ']
      rw [hpow]
      have hmul12 : (1 : ℝ) / 4 * ((A.card : ℝ) * (pr : ℝ)) ≤
          (1 - (1 - (pr : ℝ)) ^ A.card) * (1 - (pr : ℝ)) ^ B.card := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) pr.2.1]
      have := mul_le_mul_of_nonneg_right hmul12 (pow_nonneg pr.2.1 (dB p q (j + 1)))
      linarith
    have hq_eq : (betaB p q j : ℝ) / (q : ℝ) +
        ((q : ℝ) - ((dB p q (j + 1) + 1 : ℕ) : ℝ) * (p : ℝ)) / (q : ℝ) =
        (betaB p q (j + 1) : ℝ) / (q : ℝ) := by
      have hnat := betaB_succ_eq hp hpq (j := j)
      have hr' : (betaB p q (j + 1) : ℝ) + ((dB p q (j + 1) + 1 : ℕ) : ℝ) * (p : ℝ) =
          (betaB p q j : ℝ) + (q : ℝ) := by exact_mod_cast hnat
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      field_simp; linarith
    calc cB j / 8 * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ))
      _ = (n : ℝ) / 2 * ((1 : ℝ) / 4 * (cB j * (n : ℝ) ^ ((betaB p q j : ℝ) / (q : ℝ))) *
            (pr : ℝ) ^ (dB p q (j + 1) + 1)) := by
          have h1 := n_mul_pr_pow (by omega) hn pr hpr (dB p q (j + 1) + 1)
          have h2 : (n : ℝ) ^ ((betaB p q j : ℝ) / (q : ℝ)) *
              ((n : ℝ) * (pr : ℝ) ^ (dB p q (j + 1) + 1)) =
              (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)) := by
            rw [h1, ← Real.rpow_add hn_pos, hq_eq]
          rw [← h2]; ring
      _ ≤ (s.card : ℝ) * ((1 : ℝ) / 4 * (A.card : ℝ) * (pr : ℝ) ^ (dB p q (j + 1) + 1)) := by
          refine mul_le_mul hs_ge ?_
            (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (cB_pos j).le (Real.rpow_nonneg (Nat.cast_nonneg n) _)))
              (pow_nonneg pr.2.1 _)) (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_ge (by norm_num))
            (pow_nonneg pr.2.1 _)
      _ = ∑ _w ∈ s, (1 : ℝ) / 4 * (A.card : ℝ) * (pr : ℝ) ^ (dB p q (j + 1) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real {G | P w (edgeFinset n G ∩ U w)} :=
          Finset.sum_le_sum heach_w
  have ha : cB (j + 1) * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)) ≤
      cB j / 8 * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)) / 2 := by
    unfold cB; rw [pow_succ]; ring_nf; exact le_rfl
  have hc := chernoff_lower_half_mu n pr s U hU hdisj P
    (cB (j + 1) * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)))
    (cB j / 8 * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ))) hsum
    (mul_nonneg (div_nonneg (cB_pos j).le (by norm_num)) (by positivity)) ha
  refine hc.trans (Real.exp_le_exp.mpr ?_)
  have hj_lt : j + 1 < p - 1 := lt_of_le_of_lt hj (tx_lt hp hcop)
  have hb1 : (1 : ℝ) ≤ (betaB p q (j + 1) : ℝ) := by
    exact_mod_cast (betaB_bounds hp hcop hj_lt).1
  have hmono : (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤ (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (div_le_div_of_nonneg_right hb1 (Nat.cast_nonneg q))
  have hcB_mono : cB (tx p q) ≤ cB j := by
    unfold cB
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  nlinarith [cB_pos (tx p q), Real.rpow_nonneg (Nat.cast_nonneg n) ((1 : ℝ) / (q : ℝ))]

lemma prob_not_GoodPrivB_le {p q n M : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (F : Finset (Sym2 (Fin n))) (hFM : F.card ≤ M) (hFr : ∀ e ∈ F, ∀ i, r i ∉ e)
    (hbig : 20 * Cused p q M ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :
    ∀ j ≤ tx p q,
      (SimpleGraph.binomialRandom (Fin n) pr).real
        {G : SimpleGraph (Fin n) |
          GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
          ¬ GoodPrivB p q n r F (edgeFinset n G) j} ≤
        2 * (M : ℝ) * ((j + 1 : ℕ) : ℝ) * Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))
  | 0, _ => by
      have hsub : {G : SimpleGraph (Fin n) |
          GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
          ¬ GoodPrivB p q n r F (edgeFinset n G) 0} ⊆
          {G | ¬ GoodPrivB p q n r F (edgeFinset n G) 0} := fun _ h => h.2.2
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
      simpa using prob_not_GoodPrivB_zero_le hp hpq hcop hn hM pr hpr r hr F hFM hFr hbig
  | j + 1, hj => by
      have ih := prob_not_GoodPrivB_le hp hpq hcop hn hM pr hpr r hr F hFM hFr hbig j (by omega)
      have hsub : {G : SimpleGraph (Fin n) |
          GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
          ¬ GoodPrivB p q n r F (edgeFinset n G) (j + 1)} ⊆
          {G | GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
            ¬ GoodPrivB p q n r F (edgeFinset n G) j} ∪
          ⋃ z ∈ endVertsF F, {G | GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
            GoodPrivB p q n r F (edgeFinset n G) j ∧
            ((privB p q n r F (edgeFinset n G) z (j + 1)).card : ℝ) ≤
              cB (j + 1) * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ))} := by
        intro G ⟨hMax, hAll, hnot⟩
        by_cases hPBj : GoodPrivB p q n r F (edgeFinset n G) j
        · refine Or.inr ?_
          simp only [GoodPrivB, not_forall, not_le] at hnot
          obtain ⟨z, hz, m, hm, hlt⟩ := hnot
          have hmeq : m = j + 1 := by
            by_contra hne
            exact absurd (hPBj z hz m (by omega)) (not_le_of_gt hlt)
          subst hmeq
          exact Set.mem_biUnion hz ⟨hMax, hAll, hPBj, le_of_lt hlt⟩
        · exact Or.inl ⟨hMax, hAll, hPBj⟩
      have hstep : (SimpleGraph.binomialRandom (Fin n) pr).real
          (⋃ z ∈ endVertsF F, {G | GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
            GoodPrivB p q n r F (edgeFinset n G) j ∧
            ((privB p q n r F (edgeFinset n G) z (j + 1)).card : ℝ) ≤
              cB (j + 1) * (n : ℝ) ^ ((betaB p q (j + 1) : ℝ) / (q : ℝ))}) ≤
          2 * (M : ℝ) * Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
        refine (measureReal_biUnion_finset_le (endVertsF F) _).trans ?_
        calc ∑ z ∈ endVertsF F, _
          _ ≤ ∑ _z ∈ endVertsF F, Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :=
              Finset.sum_le_sum fun z hz =>
                prob_not_GoodPrivB_step_le hp hpq hcop hn hM pr hpr r hr F hFM hFr hbig j hj z hz
          _ = ((endVertsF F).card : ℝ) * Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (M : ℝ) * Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
              exact_mod_cast (card_endVertsF_le F).trans (by omega : 2 * F.card ≤ 2 * M)
      have hmain := (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (add_le_add ih hstep))
      have hcast : 2 * (M : ℝ) * ((j + 1 : ℕ) : ℝ) * Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) +
          2 * (M : ℝ) * Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) =
          2 * (M : ℝ) * ((j + 1 + 1 : ℕ) : ℝ) * Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
        push_cast; ring
      linarith

/-! ## Part 5: `privT` Lower Bounds (Base `k = 0` and Step `k + 1`) -/

lemma prob_not_GoodPrivT_zero_elem_le {p q n M : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hn : 1 ≤ n) (_hM : 1 ≤ M) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (F : Finset (Sym2 (Fin n))) (hFM : F.card ≤ M) (hFdiag : ∀ e ∈ F, ¬ e.IsDiag)
    (hFr : ∀ e ∈ F, ∀ i, r i ∉ e)
    (hbig : 20 * Cused p q M ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))
    (e : Sym2 (Fin n)) (he : e ∈ F) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) |
        GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
        GoodPrivB p q n r F (edgeFinset n G) (tx p q) ∧
        (((privT p q n r F (edgeFinset n G) e 0) \ (if 0 = st p q then VsetH2 p q n else ∅)).card : ℝ) ≤
          cT p q 0 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ))} ≤
      Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := fun h => hFdiag s(x, y) he (Sym2.mk_isDiag_iff.mpr h)
    have hxF : x ∈ endVertsF F :=
      Finset.mem_biUnion.mpr ⟨s(x, y), he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left x y⟩⟩
    have hyF : y ∈ endVertsF F :=
      Finset.mem_biUnion.mpr ⟨s(x, y), he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right x y⟩⟩
    let Ucut := cutTF0 p q n r F
    let Xforb : Finset (Fin n) := if 0 = st p q then VsetH2 p q n else ∅
    let Good : Finset (Sym2 (Fin n)) → Prop := fun Hout =>
      GoodMaxDeg p q n Hout ∧
      ((allUsedBF p q n r F Hout (tx p q + 1)).card : ℝ) ≤ Cused p q M * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) ∧
      GoodPrivB p q n r F Hout (tx p q)
    let Bad : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop := fun Hout Hin =>
      (((privT p q n r F (Hout ∪ Hin) s(x, y) 0) \ Xforb).card : ℝ) ≤
        cT p q 0 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ))
    have hsub_top : {G : SimpleGraph (Fin n) |
        GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
        GoodPrivB p q n r F (edgeFinset n G) (tx p q) ∧
        (((privT p q n r F (edgeFinset n G) s(x, y) 0) \ Xforb).card : ℝ) ≤
          cT p q 0 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ))} ⊆
        {G | Good (edgeFinset n G \ Ucut (edgeFinset n G)) ∧
          Bad (edgeFinset n G \ Ucut (edgeFinset n G)) (edgeFinset n G ∩ Ucut (edgeFinset n G))} := by
      intro G ⟨hMax, hAll, hPB, hcard⟩
      have hsplit : (edgeFinset n G \ Ucut (edgeFinset n G)) ∪ (edgeFinset n G ∩ Ucut (edgeFinset n G)) =
          edgeFinset n G := Finset.sdiff_union_inter _ _
      have hsc0 := (cutTF0_selfConsistent r hr F hFr (edgeFinset n G) ∅ (Finset.empty_subset _)).1
      have hlayer0 : ∀ z' ∈ endVertsF F, ∀ m ≤ tx p q,
          layerBSet p q n r z' (edgeFinset n G \ Ucut (edgeFinset n G)) m =
            layerBSet p q n r z' (edgeFinset n G) m := fun z' hz' m hm => by
        have h := hsc0 z' hz' m hm; simpa using h
      have hallU0 : ∀ m ≤ tx p q + 1,
          allUsedBF p q n r F (edgeFinset n G \ Ucut (edgeFinset n G)) m =
            allUsedBF p q n r F (edgeFinset n G) m := by
        intro m hm
        cases m with
        | zero => rfl
        | succ m' =>
            simp only [allUsedBF]; congr 1
            refine Finset.biUnion_congr rfl fun z' hz' => Finset.biUnion_congr rfl fun l hl => ?_
            exact hlayer0 z' hz' l (by have := Finset.mem_range.mp hl; omega)
      refine ⟨⟨fun v => ?_, ?_, fun z' hz' m hm => ?_⟩, by dsimp only [Bad]; rwa [hsplit]⟩
      · have hsub_f : (Finset.univ.filter fun w => s(v, w) ∈ edgeFinset n G \ Ucut (edgeFinset n G)) ⊆
            (Finset.univ.filter fun w => s(v, w) ∈ edgeFinset n G) :=
          fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).2).1⟩
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub_f)).trans (hMax v)
      · rw [hallU0 (tx p q + 1) le_rfl]
        exact card_allUsedBF_le hp hcop hn r hr F hFM hFr (edgeFinset n G) hAll (tx p q + 1) le_rfl
      · have hpriv_eq : privB p q n r F (edgeFinset n G \ Ucut (edgeFinset n G)) z' m =
            privB p q n r F (edgeFinset n G) z' m := by
          unfold privB
          rw [hlayer0 z' hz' m hm, hallU0 m (by omega)]
          refine Finset.filter_congr fun w _ => forall₂_congr fun z2 hz2 => imp_congr_right fun _ => ?_
          rw [hlayer0 z2 hz2 m hm]
        rw [hpriv_eq]; exact hPB z' hz' m hm
    refine (measureReal_mono hsub_top (measure_ne_top _ _)).trans ?_
    refine binomialRandom_real_selfConsistent_cut_le n pr Ucut
      (fun E => crossCut_subset_allEdges n _ _)
      (fun E E' hE' => (cutTF0_selfConsistent r hr F hFr E E' hE').2)
      Good Bad (Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) (Real.exp_nonneg _) ?_
    intro E0 _ hdisj0 ⟨hMax0, hallU_card, hPB0⟩
    have hlayer_inv : ∀ E' ⊆ Ucut E0, ∀ z' ∈ endVertsF F, ∀ m ≤ tx p q,
        layerBSet p q n r z' (E0 ∪ E') m = layerBSet p q n r z' E0 m := by
      intro E' hE' z' hz' m hm
      have h := (cutTF0_selfConsistent r hr F hFr E0 E' hE').1 z' hz' m hm
      rwa [Finset.sdiff_eq_self_of_disjoint hdisj0] at h
    have hallU_inv : ∀ E' ⊆ Ucut E0, ∀ m ≤ tx p q + 1,
        allUsedBF p q n r F (E0 ∪ E') m = allUsedBF p q n r F E0 m := by
      intro E' hE' m hm
      cases m with
      | zero => rfl
      | succ m' =>
          simp only [allUsedBF]; congr 1
          refine Finset.biUnion_congr rfl fun z' hz' => Finset.biUnion_congr rfl fun l hl => ?_
          exact hlayer_inv E' hE' z' hz' l (by have := Finset.mem_range.mp hl; omega)
    set S_prev := allUsedBF p q n r F E0 (tx p q)
    set S_cur := allUsedBF p q n r F E0 (tx p q + 1)
    set Ax := privB p q n r F E0 x (tx p q)
    set Ay := privB p q n r F E0 y (tx p q)
    set B := (S_cur \ S_prev) \ (Ax ∪ Ay)
    set R := (slotT p q 0).image r
    set s := (Finset.univ \ (S_cur ∪ Xforb)).filter (fun w => ∀ u ∈ S_prev, s(w, u) ∉ E0)
    have hAx_sub_front : Ax ⊆ S_cur \ S_prev := by
      intro v hv
      obtain ⟨hvL, hvNot⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1
      exact Finset.mem_sdiff.mpr ⟨(mem_allUsedBF_iff r F E0 (tx p q + 1) v).mpr
        (Or.inr ⟨x, hxF, tx p q, by omega, hvL⟩), hvNot⟩
    have hAy_sub_front : Ay ⊆ S_cur \ S_prev := by
      intro v hv
      obtain ⟨hvL, hvNot⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1
      exact Finset.mem_sdiff.mpr ⟨(mem_allUsedBF_iff r F E0 (tx p q + 1) v).mpr
        (Or.inr ⟨y, hyF, tx p q, by omega, hvL⟩), hvNot⟩
    have hAB_sub : Ax ∪ Ay ∪ B ∪ R ⊆ S_cur := by
      intro v hv
      simp only [Finset.mem_union] at hv
      rcases hv with ((hvAx | hvAy) | hvB) | hvR
      · exact (Finset.mem_sdiff.mp (hAx_sub_front hvAx)).1
      · exact (Finset.mem_sdiff.mp (hAy_sub_front hvAy)).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvB).1).1
      · rcases Finset.mem_image.mp hvR with ⟨i, _, rfl⟩
        rw [mem_allUsedBF_iff]
        exact Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
    let U : Fin n → Finset (Sym2 (Fin n)) := fun w => (Ax ∪ Ay ∪ B ∪ R).image (fun v => s(w, v))
    have hU_sub_cut : ∀ w ∈ s, U w ⊆ Ucut E0 := by
      intro w hw e he
      rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
      have hwS : w ∈ Finset.univ \ S_cur := by
        have h1 := (Finset.mem_filter.mp hw).1
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ h)⟩
      have hwv : w ≠ v := fun h => (Finset.mem_sdiff.mp hwS).2 (h ▸ hAB_sub hv)
      refine (mem_crossCut_iff hwv).mpr (Or.inl ⟨hwS, ?_⟩)
      simp only [Finset.mem_union] at hv ⊢
      rcases hv with ((hvAx | hvAy) | hvB) | hvR
      · exact Or.inl (hAx_sub_front hvAx)
      · exact Or.inl (hAy_sub_front hvAy)
      · exact Or.inl (Finset.mem_sdiff.mp hvB).1
      · exact Or.inr hvR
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
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1).1).2
          (Finset.mem_union_left _ (h2 ▸ hAB_sub hv2))
    let P : Fin n → Finset (Sym2 (Fin n)) → Prop := fun w E =>
      (∃ a ∈ Ax, s(w, a) ∈ E) ∧ (∃ b ∈ Ay, s(w, b) ∈ E) ∧
      (∀ u ∈ B, s(w, u) ∉ E) ∧ (∀ c ∈ R, s(w, c) ∈ E)
    have hAxAy_disj : Disjoint Ax Ay := by
      rw [Finset.disjoint_left]; intro v hvx hvy
      exact (Finset.mem_filter.mp hvx).2 y hyF hxy.symm (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvy).1).1
    have hsub_ev : {G : SimpleGraph (Fin n) | Bad E0 (edgeFinset n G ∩ Ucut E0)} ⊆
        {G | ((s.filter (fun w => P w (edgeFinset n G ∩ U w))).card : ℝ) ≤
          cT p q 0 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ))} := by
      intro G hG
      dsimp only [Bad, Set.mem_ofPred_eq] at hG
      refine le_trans ?_ hG
      have hsubI : edgeFinset n G ∩ Ucut E0 ⊆ Ucut E0 := Finset.inter_subset_right
      have hsub_s : s.filter (fun w => P w (edgeFinset n G ∩ U w)) ⊆
          privT p q n r F (E0 ∪ (edgeFinset n G ∩ Ucut E0)) s(x, y) 0 \ Xforb := by
        intro w hw
        obtain ⟨hws, ⟨a, haAx, hwa⟩, ⟨b, hbAy, hwb⟩, hB, hR⟩ := Finset.mem_filter.mp hw
        obtain ⟨hwSX, hwClean⟩ := Finset.mem_filter.mp hws
        have hwnotS : w ∉ S_cur := fun h => (Finset.mem_sdiff.mp hwSX).2 (Finset.mem_union_left _ h)
        have hwnotX : w ∉ Xforb := fun h => (Finset.mem_sdiff.mp hwSX).2 (Finset.mem_union_right _ h)
        rw [Finset.mem_sdiff, privT, Finset.mem_filter, Finset.mem_sdiff, allUsedTF,
          hallU_inv _ hsubI (tx p q + 1) le_rfl]
        refine ⟨⟨⟨?_, hwnotS⟩, fun e' he' hne' hmem => ?_⟩, hwnotX⟩
        · simp only [trunkSetSym2_mk]
          rw [trunkSet_zero_eq, Finset.mem_filter]
          refine ⟨Finset.mem_univ w, fun huB => hwnotS ?_, ?_, fun i hi => ?_⟩
          · rw [mem_allUsedBF_iff]
            rcases Finset.mem_union.mp huB with hb2 | hbi
            · rcases Finset.mem_union.mp hb2 with hr_m | hwxy
              · exact Or.inl (Finset.mem_union_left _ hr_m)
              · rcases Finset.mem_insert.mp hwxy with rfl | hwy
                · rcases Finset.mem_biUnion.mp hxF with ⟨e0, he0, hxe0⟩
                  exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e0, he0, hxe0⟩))
                · rw [Finset.mem_singleton.mp hwy]
                  rcases Finset.mem_biUnion.mp hyF with ⟨e0, he0, hye0⟩
                  exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e0, he0, hye0⟩))
            · rcases Finset.mem_biUnion.mp hbi with ⟨m, hm, hvm⟩
              have hm_le : m ≤ tx p q := by have := Finset.mem_range.mp hm; omega
              rcases Finset.mem_union.mp hvm with hvx | hvy
              · exact Or.inr ⟨x, hxF, m, Finset.mem_range.mp hm, by rwa [hlayer_inv _ hsubI x hxF m hm_le] at hvx⟩
              · exact Or.inr ⟨y, hyF, m, Finset.mem_range.mp hm, by rwa [hlayer_inv _ hsubI y hyF m hm_le] at hvy⟩
          · refine ⟨a, ?_, b, ?_, fun h => Finset.disjoint_left.mp hAxAy_disj haAx (h ▸ hbAy), ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hlayer_inv _ hsubI x hxF (tx p q) le_rfl]
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp haAx).1).1
            · rw [hlayer_inv _ hsubI y hyF (tx p q) le_rfl]
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hbAy).1).1
            · intro hay; subst hay
              apply (Finset.mem_sdiff.mp (hAx_sub_front haAx)).2
              rw [mem_allUsedBF_iff]
              rcases Finset.mem_biUnion.mp hyF with ⟨e0, he0, hye0⟩
              exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e0, he0, hye0⟩))
            · intro m hm haL
              rw [hlayer_inv _ hsubI y hyF m (by omega)] at haL
              exact (Finset.mem_sdiff.mp (hAx_sub_front haAx)).2
                ((mem_allUsedBF_iff r F E0 (tx p q) a).mpr (Or.inr ⟨y, hyF, m, hm, haL⟩))
            · intro hbx; subst hbx
              apply (Finset.mem_sdiff.mp (hAy_sub_front hbAy)).2
              rw [mem_allUsedBF_iff]
              rcases Finset.mem_biUnion.mp hxF with ⟨e0, he0, hxe0⟩
              exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e0, he0, hxe0⟩))
            · intro m hm hbL
              rw [hlayer_inv _ hsubI x hxF m (by omega)] at hbL
              exact (Finset.mem_sdiff.mp (hAy_sub_front hbAy)).2
                ((mem_allUsedBF_iff r F E0 (tx p q) b).mpr (Or.inr ⟨x, hxF, m, hm, hbL⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwa).1,
                hU_sub_cut w hws (Finset.mem_inter.mp hwa).2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwb).1,
                hU_sub_cut w hws (Finset.mem_inter.mp hwb).2⟩)
          · have hri : r i ∈ R := Finset.mem_image_of_mem r hi
            have hmemI := hR (r i) hri
            exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hmemI).1,
              hU_sub_cut w hws (Finset.mem_inter.mp hmemI).2⟩)
        · -- `w ∉ trunkSetSym2 e' 0` for `e' ∈ F, e' ≠ s(x, y)`
          induction e' using Sym2.ind with
          | _ x' y' =>
            simp only [trunkSetSym2_mk] at hmem
            rw [trunkSet_zero_eq, Finset.mem_filter] at hmem
            obtain ⟨_, _, ⟨a', ha'L, b', hb'L, _, _, _, _, _, hwa', hwb'⟩, _⟩ := hmem
            have hx'y' : x' ≠ y' := fun h => hFdiag s(x', y') he' (Sym2.mk_isDiag_iff.mpr h)
            have hx'F : x' ∈ endVertsF F :=
              Finset.mem_biUnion.mpr ⟨s(x', y'), he', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left x' y'⟩⟩
            have hy'F : y' ∈ endVertsF F :=
              Finset.mem_biUnion.mpr ⟨s(x', y'), he', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right x' y'⟩⟩
            -- At least one of `x', y'` is not in `{x, y}`
            have hex_diff : (x' ≠ x ∧ x' ≠ y) ∨ (y' ≠ x ∧ y' ≠ y) := by
              by_contra h
              push Not at h
              rcases h with ⟨h1, h2⟩
              by_cases hx1 : x' = x
              · have hy1 : y' = y := by
                  by_contra hyne
                  have := h2 (by intro h'; exact hx'y' (hx1.trans h'.symm))
                  exact hyne this
                exact hne' (by rw [hx1, hy1])
              · have hx2 : x' = y := h1 hx1
                have hy2 : y' = x := by
                  by_contra hyne
                  have := h2 hyne
                  exact hx'y' (hx2.trans this.symm)
                exact hne' (by rw [hx2, hy2, Sym2.eq_swap])
            -- Helper: if `z' ∈ endVertsF F`, `z' ≠ x`, `z' ≠ y`, `u ∈ layerBSet r z' (E0 ∪ E') tx`, `s(w, u) ∈ E0 ∪ E'`, contradiction
            have hcontra : ∀ (z' : Fin n) (_ : z' ∈ endVertsF F), z' ≠ x → z' ≠ y →
                ∀ u ∈ layerBSet p q n r z' (E0 ∪ (edgeFinset n G ∩ Ucut E0)) (tx p q),
                  s(w, u) ∈ E0 ∪ (edgeFinset n G ∩ Ucut E0) → False := by
              intro z' hz' hzx hzy u huL hwu
              rw [hlayer_inv _ hsubI z' hz' (tx p q) le_rfl] at huL
              by_cases huPrev : u ∈ S_prev
              · rcases Finset.mem_union.mp hwu with hwu0 | hwuI
                · exact hwClean u huPrev hwu0
                · have hu_notR : u ∉ R := by
                    intro h; rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩
                    exact Finset.disjoint_left.mp (layerBSet_disjoint_baseVerts1 r z' E0 (tx p q)) huL
                      (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
                  obtain ⟨u1, hu1, u2, hu2, heq⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hwuI).2).2
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
                  · rcases Finset.mem_union.mp hu2 with huF | huR
                    · exact (Finset.mem_sdiff.mp huF).2 (h2 ▸ huPrev)
                    · exact hu_notR (h2 ▸ huR)
                  · exact (Finset.mem_sdiff.mp hu1).2 (allUsedBF_mono p q n r F E0 (Nat.le_succ _) (h2 ▸ huPrev))
              · have huB : u ∈ B := by
                  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, huPrev⟩, fun huA => ?_⟩
                  · rw [mem_allUsedBF_iff]; exact Or.inr ⟨z', hz', tx p q, by omega, huL⟩
                  · rcases Finset.mem_union.mp huA with huAx | huAy
                    · exact (Finset.mem_filter.mp huAx).2 z' hz' hzx huL
                    · exact (Finset.mem_filter.mp huAy).2 z' hz' hzy huL
                have hmemU : s(w, u) ∈ U w :=
                  Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_right _ huB))
                have hmemCut : s(w, u) ∈ Ucut E0 := hU_sub_cut w hws hmemU
                rcases Finset.mem_union.mp hwu with hwu0 | hwuI
                · exact Finset.disjoint_right.mp hdisj0 hmemCut hwu0
                · exact hB u huB (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwuI).1, hmemU⟩)
            rcases hex_diff with ⟨hx1, hx2⟩ | ⟨hy1, hy2⟩
            · exact hcontra x' hx'F hx1 hx2 a' ha'L hwa'
            · exact hcontra y' hy'F hy1 hy2 b' hb'L hwb'
      exact_mod_cast Finset.card_le_card hsub_s
    refine (measureReal_mono hsub_ev (measure_ne_top _ _)).trans ?_
    -- Disjointness of `Ax, Ay, B, R`
    have hR_sub_prev : R ⊆ S_prev := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      rw [mem_allUsedBF_iff]; exact Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
    have hAxB : Disjoint Ax B := Finset.disjoint_left.mpr fun v hvx hvB =>
      (Finset.mem_sdiff.mp hvB).2 (Finset.mem_union_left _ hvx)
    have hAyB : Disjoint Ay B := Finset.disjoint_left.mpr fun v hvy hvB =>
      (Finset.mem_sdiff.mp hvB).2 (Finset.mem_union_right _ hvy)
    have hAxR : Disjoint Ax R := Finset.disjoint_left.mpr fun v hvx hvR =>
      (Finset.mem_sdiff.mp (hAx_sub_front hvx)).2 (hR_sub_prev hvR)
    have hAyR : Disjoint Ay R := Finset.disjoint_left.mpr fun v hvy hvR =>
      (Finset.mem_sdiff.mp (hAy_sub_front hvy)).2 (hR_sub_prev hvR)
    have hBR : Disjoint B R := Finset.disjoint_left.mpr fun v hvB hvR =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvB).1).2 (hR_sub_prev hvR)
    have hR_card : R.card = dT p q 0 := by
      rw [Finset.card_image_of_injective _ hr, card_slotT (Nat.zero_le _)]
    have hAx_ge : cB (tx p q) * (n : ℝ) ^ ((betaB p q (tx p q) : ℝ) / (q : ℝ)) ≤ (Ax.card : ℝ) :=
      hPB0 x hxF (tx p q) le_rfl
    have hAy_ge : cB (tx p q) * (n : ℝ) ^ ((betaB p q (tx p q) : ℝ) / (q : ℝ)) ≤ (Ay.card : ℝ) :=
      hPB0 y hyF (tx p q) le_rfl
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hScur_pr : (S_cur.card : ℝ) * (pr : ℝ) ≤ 1 / 2 := by
      have hmul : (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) * (pr : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) := by
        rw [hpr, ← Real.rpow_add hn_pos]; congr 1; ring
      have hmul1 : (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) = 1 := by
        rw [← Real.rpow_add hn_pos]; simp
      calc (S_cur.card : ℝ) * (pr : ℝ)
        _ ≤ (Cused p q M * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ))) * (pr : ℝ) :=
            mul_le_mul_of_nonneg_right hallU_card pr.2.1
        _ = Cused p q M * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) := by rw [mul_assoc, hmul]
        _ ≤ ((1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 1 / 20 := by rw [mul_assoc, hmul1, mul_one]
        _ ≤ 1 / 2 := by norm_num
    have hAx_pr : (Ax.card : ℝ) * (pr : ℝ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun v hv => (Finset.mem_sdiff.mp (hAx_sub_front hv)).1)) pr.2.1).trans hScur_pr
    have hAy_pr : (Ay.card : ℝ) * (pr : ℝ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun v hv => (Finset.mem_sdiff.mp (hAy_sub_front hv)).1)) pr.2.1).trans hScur_pr
    have hB_pr : (B.card : ℝ) * (pr : ℝ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun v hv => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1)) pr.2.1).trans hScur_pr
    have hX_le : (Xforb.card : ℝ) ≤ (n : ℝ) / 4 := by
      by_cases h0 : 0 = st p q
      · simp only [Xforb, h0, ↓reduceIte]
        have hV_le : (VsetH2 p q n).card ≤ mVH2 p q n := by
          have h1 : (VsetH2 p q n).card ≤ (Finset.range (mVH2 p q n)).card := by
            refine Finset.card_le_card_of_injOn (fun v : Fin n => v.val) ?_ ?_
            · intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
            · intro u _ v _ h; exact Fin.ext h
          simpa using h1
        have hmV_le : (mVH2 p q n : ℝ) ≤ (1 : ℝ) / 4 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
          Nat.floor_le (by positivity)
        have hnpq_le : (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (n : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
            ((div_le_one (by exact_mod_cast (by omega : 0 < q))).mpr (by exact_mod_cast (by omega : p ≤ q)))
        have hcast : ((VsetH2 p q n).card : ℝ) ≤ (mVH2 p q n : ℝ) := by exact_mod_cast hV_le
        linarith
      · simp only [Xforb, h0, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
    have hs_ge : (n : ℝ) / 2 ≤ (s.card : ℝ) := by
      have hclean := card_cleanW_ge hp hpq hn E0 hMax0 S_cur Xforb hallU_card hX_le hbig
      refine hclean.trans ?_
      have hsub_c : (Finset.univ \ (S_cur ∪ Xforb)).filter (fun w => ∀ u ∈ S_cur, s(w, u) ∉ E0) ⊆ s := by
        intro w hw
        obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hw1, fun u hu => hw2 u (allUsedBF_mono p q n r F E0 (Nat.le_succ _) hu)⟩
      exact_mod_cast Finset.card_le_card hsub_c
    have hsum : (cB (tx p q)) ^ 2 / 16 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)) ≤
        ∑ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real {G | P w (edgeFinset n G ∩ U w)} := by
      have heach_w : ∀ w ∈ s, (1 : ℝ) / 8 * (Ax.card : ℝ) * (Ay.card : ℝ) * (pr : ℝ) ^ (dT p q 0 + 2) ≤
          (SimpleGraph.binomialRandom (Fin n) pr).real {G | P w (edgeFinset n G ∩ U w)} := by
        intro w hw
        have hwS : w ∉ S_cur := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2 (Finset.mem_union_left _ h)
        have hwAx : w ∉ Ax := fun h => hwS (hAB_sub (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
        have hwAy : w ∉ Ay := fun h => hwS (hAB_sub (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
        have hwB : w ∉ B := fun h => hwS (hAB_sub (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
        have hwR : w ∉ R := fun h => hwS (hAB_sub (Finset.mem_union_right _ h))
        have hset_w : {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ U w)} =
            {G | (∃ a ∈ Ax, s(w, a) ∈ edgeFinset n G) ∧ (∃ b ∈ Ay, s(w, b) ∈ edgeFinset n G) ∧
              (∀ u ∈ B, s(w, u) ∉ edgeFinset n G) ∧ (∀ c ∈ R, s(w, c) ∈ edgeFinset n G)} := by
          ext G; simp only [Set.mem_ofPred_eq, P, Finset.mem_inter]
          refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
          · exact exists_congr fun a => and_congr_right fun ha =>
              ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))⟩⟩
          · exact exists_congr fun b => and_congr_right fun hb =>
              ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hb)))⟩⟩
          · exact forall₂_congr fun u hu =>
              not_congr ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu))⟩⟩
          · exact forall₂_congr fun c hc =>
              ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_right _ hc)⟩⟩
        rw [hset_w, prob_hit2_avoid_all pr w Ax Ay B R hwAx hwAy hwB hwR hAxAy_disj hAxB hAxR hAyB hAyR hBR, hR_card]
        have h1 : (Ax.card : ℝ) * (pr : ℝ) / 2 ≤ 1 - (1 - (pr : ℝ)) ^ Ax.card :=
          one_sub_pow_ge_half_mul pr.2.1 pr.2.2 Ax.card hAx_pr
        have h2 : (Ay.card : ℝ) * (pr : ℝ) / 2 ≤ 1 - (1 - (pr : ℝ)) ^ Ay.card :=
          one_sub_pow_ge_half_mul pr.2.1 pr.2.2 Ay.card hAy_pr
        have h3 : (1 : ℝ) / 2 ≤ (1 - (pr : ℝ)) ^ B.card := by
          linarith [one_sub_pow_le_mul pr.2.1 pr.2.2 B.card]
        have hnnx : 0 ≤ (Ax.card : ℝ) * (pr : ℝ) / 2 :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) pr.2.1) (by norm_num)
        have hnny : 0 ≤ (Ay.card : ℝ) * (pr : ℝ) / 2 :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) pr.2.1) (by norm_num)
        have h12 : ((Ax.card : ℝ) * (pr : ℝ) / 2) * ((Ay.card : ℝ) * (pr : ℝ) / 2) ≤
            (1 - (1 - (pr : ℝ)) ^ Ax.card) * (1 - (1 - (pr : ℝ)) ^ Ay.card) :=
          mul_le_mul h1 h2 hnny (hnnx.trans h1)
        have h123 : (1 : ℝ) / 8 * ((Ax.card : ℝ) * (Ay.card : ℝ) * (pr : ℝ) ^ 2) ≤
            (1 - (1 - (pr : ℝ)) ^ Ax.card) * (1 - (1 - (pr : ℝ)) ^ Ay.card) * (1 - (pr : ℝ)) ^ B.card := by
          have hmul := mul_le_mul h12 h3 (by norm_num) ((mul_nonneg hnnx hnny).trans h12)
          linarith
        have hpow : (pr : ℝ) ^ (dT p q 0 + 2) = (pr : ℝ) ^ 2 * (pr : ℝ) ^ (dT p q 0) := by
          rw [← pow_add, Nat.add_comm]
        rw [hpow]
        have := mul_le_mul_of_nonneg_right h123 (pow_nonneg pr.2.1 (dT p q 0))
        linarith
      have hq_eq : (betaB p q (tx p q) : ℝ) / (q : ℝ) + (betaB p q (tx p q) : ℝ) / (q : ℝ) +
          ((q : ℝ) - ((dT p q 0 + 2 : ℕ) : ℝ) * (p : ℝ)) / (q : ℝ) =
          (betaT p q 0 : ℝ) / (q : ℝ) := by
        have htx_eq : (betaB p q (tx p q) : ℝ) = (p : ℝ) - 1 := by
          rw [betaB_tx hp hcop]
          have hp1 : (p - 1 : ℕ) + 1 = p := by omega
          have hr' : (((p - 1 : ℕ) + 1 : ℕ) : ℝ) = (p : ℝ) := by exact_mod_cast hp1
          push_cast at hr'; linarith
        have hT0 := betaT_zero_eq hp hpq
        have hT0r : ((betaT p q 0 + dT p q 0 * p : ℕ) : ℝ) = ((q - 2 : ℕ) : ℝ) := by exact_mod_cast hT0
        have hq2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
          have h : (q - 2) + 2 = q := by omega
          have hr' : (((q - 2) + 2 : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast h
          push_cast at hr'; linarith
        push_cast at hT0r; rw [hq2] at hT0r
        have hdT2 : ((dT p q 0 + 2 : ℕ) : ℝ) = (dT p q 0 : ℝ) + 2 := by push_cast; ring
        have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        rw [htx_eq, hdT2]; field_simp; linarith
      calc (cB (tx p q)) ^ 2 / 16 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ))
        _ = (n : ℝ) / 2 * ((1 : ℝ) / 8 *
              (cB (tx p q) * (n : ℝ) ^ ((betaB p q (tx p q) : ℝ) / (q : ℝ))) *
              (cB (tx p q) * (n : ℝ) ^ ((betaB p q (tx p q) : ℝ) / (q : ℝ))) *
              (pr : ℝ) ^ (dT p q 0 + 2)) := by
            have h1 := n_mul_pr_pow (by omega) hn pr hpr (dT p q 0 + 2)
            have h2 : (n : ℝ) ^ ((betaB p q (tx p q) : ℝ) / (q : ℝ)) *
                (n : ℝ) ^ ((betaB p q (tx p q) : ℝ) / (q : ℝ)) *
                ((n : ℝ) * (pr : ℝ) ^ (dT p q 0 + 2)) =
                (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)) := by
              rw [h1, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, hq_eq]
            rw [← h2]; ring
        _ ≤ (s.card : ℝ) * ((1 : ℝ) / 8 * (Ax.card : ℝ) * (Ay.card : ℝ) * (pr : ℝ) ^ (dT p q 0 + 2)) := by
            refine mul_le_mul hs_ge ?_ ?_ (Nat.cast_nonneg _)
            · have hmulA := mul_le_mul hAx_ge hAy_ge (mul_nonneg (cB_pos _).le (by positivity)) (Nat.cast_nonneg _)
              have h8 := mul_le_mul_of_nonneg_left hmulA (by norm_num : (0 : ℝ) ≤ 1 / 8)
              have := mul_le_mul_of_nonneg_right h8 (pow_nonneg pr.2.1 (dT p q 0 + 2))
              linarith
            · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (cB_pos _).le (by positivity)))
                (mul_nonneg (cB_pos _).le (by positivity))) (pow_nonneg pr.2.1 _)
        _ = ∑ _w ∈ s, (1 : ℝ) / 8 * (Ax.card : ℝ) * (Ay.card : ℝ) * (pr : ℝ) ^ (dT p q 0 + 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real {G | P w (edgeFinset n G ∩ U w)} :=
            Finset.sum_le_sum heach_w
    have ha : cT p q 0 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)) ≤
        (cB (tx p q)) ^ 2 / 16 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)) / 2 := by
      unfold cT; ring_nf; exact le_rfl
    have hc := chernoff_lower_half_mu n pr s U hU hdisj P
      (cT p q 0 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)))
      ((cB (tx p q)) ^ 2 / 16 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ))) hsum
      (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ha
    refine hc.trans (Real.exp_le_exp.mpr ?_)
    have hb1 : (1 : ℝ) ≤ (betaT p q 0 : ℝ) := by exact_mod_cast (betaT_bounds hp (q := q) (k := 0)).1
    have hmono : (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤ (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
        (div_le_div_of_nonneg_right hb1 (Nat.cast_nonneg q))
    have hcT_le : cT p q (st p q) ≤ (cB (tx p q)) ^ 2 / 32 := by
      unfold cT
      have h1 : ((1 : ℝ) / 16) ^ (st p q) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hnn : 0 ≤ (cB (tx p q)) ^ 2 / 32 := div_nonneg (sq_nonneg _) (by norm_num)
      nlinarith
    nlinarith [cT_pos p q (st p q), Real.rpow_nonneg (Nat.cast_nonneg n) ((1 : ℝ) / (q : ℝ))]

lemma prob_not_GoodPrivT_step_elem_le {p q n M : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hn : 1 ≤ n) (_hM : 1 ≤ M) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (F : Finset (Sym2 (Fin n))) (hFM : F.card ≤ M) (hFdiag : ∀ e ∈ F, ¬ e.IsDiag)
    (hFr : ∀ e ∈ F, ∀ i, r i ∉ e)
    (hbig : 20 * Cused p q M ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))
    (k : ℕ) (hk : k + 1 ≤ st p q) (e : Sym2 (Fin n)) (he : e ∈ F) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) |
        GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
        GoodPrivT p q n r F (edgeFinset n G) k ∧
        (((privT p q n r F (edgeFinset n G) e (k + 1)) \
          (if k + 1 = st p q then VsetH2 p q n else ∅)).card : ℝ) ≤
          cT p q (k + 1) * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ))} ≤
      Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
  let Ucut := cutTFStep p q n r F k
  let Xforb : Finset (Fin n) := if k + 1 = st p q then VsetH2 p q n else ∅
  let Good : Finset (Sym2 (Fin n)) → Prop := fun Hout =>
    GoodMaxDeg p q n Hout ∧
    ((allUsedTF p q n r F Hout (k + 1)).card : ℝ) ≤ Cused p q M * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) ∧
    GoodPrivT p q n r F Hout k
  let Bad : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop := fun Hout Hin =>
    (((privT p q n r F (Hout ∪ Hin) e (k + 1)) \ Xforb).card : ℝ) ≤
      cT p q (k + 1) * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ))
  have hsub_top : {G : SimpleGraph (Fin n) |
      GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
      GoodPrivT p q n r F (edgeFinset n G) k ∧
      (((privT p q n r F (edgeFinset n G) e (k + 1)) \ Xforb).card : ℝ) ≤
        cT p q (k + 1) * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ))} ⊆
      {G | Good (edgeFinset n G \ Ucut (edgeFinset n G)) ∧
        Bad (edgeFinset n G \ Ucut (edgeFinset n G)) (edgeFinset n G ∩ Ucut (edgeFinset n G))} := by
    intro G ⟨hMax, hAll, hPT, hcard⟩
    have hsplit : (edgeFinset n G \ Ucut (edgeFinset n G)) ∪ (edgeFinset n G ∩ Ucut (edgeFinset n G)) =
        edgeFinset n G := Finset.sdiff_union_inter _ _
    have hsc0 := cutTFStep_selfConsistent r hr F hFr k (edgeFinset n G) ∅ (Finset.empty_subset _)
    have hlayer0 : ∀ z' ∈ endVertsF F, ∀ m ≤ tx p q,
        layerBSet p q n r z' (edgeFinset n G \ Ucut (edgeFinset n G)) m =
          layerBSet p q n r z' (edgeFinset n G) m := fun z' hz' m hm => by
      have h := hsc0.1 z' hz' m hm; simpa using h
    have htrunk0 : ∀ e' ∈ F, ∀ m ≤ k,
        trunkSetSym2 p q n r e' (edgeFinset n G \ Ucut (edgeFinset n G)) m =
          trunkSetSym2 p q n r e' (edgeFinset n G) m := fun e' he' m hm => by
      have h := hsc0.2.1 e' he' m hm; simpa using h
    have hallB0 : allUsedBF p q n r F (edgeFinset n G \ Ucut (edgeFinset n G)) (tx p q + 1) =
        allUsedBF p q n r F (edgeFinset n G) (tx p q + 1) := by
      simp only [allUsedBF]; congr 1
      refine Finset.biUnion_congr rfl fun z' hz' => Finset.biUnion_congr rfl fun l hl => ?_
      exact hlayer0 z' hz' l (by have := Finset.mem_range.mp hl; omega)
    have hallT0 : ∀ m ≤ k + 1,
        allUsedTF p q n r F (edgeFinset n G \ Ucut (edgeFinset n G)) m =
          allUsedTF p q n r F (edgeFinset n G) m := by
      intro m hm
      cases m with
      | zero => exact hallB0
      | succ m' =>
          simp only [allUsedTF]; rw [hallB0]; congr 1
          refine Finset.biUnion_congr rfl fun e' he' => Finset.biUnion_congr rfl fun l hl => ?_
          exact htrunk0 e' he' l (by have := Finset.mem_range.mp hl; omega)
    refine ⟨⟨fun v => ?_, ?_, fun e' he' m hm => ?_⟩, by dsimp only [Bad]; rwa [hsplit]⟩
    · have hsub_f : (Finset.univ.filter fun w => s(v, w) ∈ edgeFinset n G \ Ucut (edgeFinset n G)) ⊆
          (Finset.univ.filter fun w => s(v, w) ∈ edgeFinset n G) :=
        fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).2).1⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub_f)).trans (hMax v)
    · rw [hallT0 (k + 1) le_rfl]
      exact card_allUsedTF_le hp hpq hcop hn r hr F hFM hFdiag hFr (edgeFinset n G) hAll (k + 1) hk
    · have hpriv_eq : privT p q n r F (edgeFinset n G \ Ucut (edgeFinset n G)) e' m =
          privT p q n r F (edgeFinset n G) e' m := by
        unfold privT
        rw [htrunk0 e' he' m hm, hallT0 m (by omega)]
        refine Finset.filter_congr fun w _ => forall₂_congr fun e2 he2 => imp_congr_right fun _ => ?_
        rw [htrunk0 e2 he2 m hm]
      rw [hpriv_eq]; exact hPT e' he' m hm
  refine (measureReal_mono hsub_top (measure_ne_top _ _)).trans ?_
  refine binomialRandom_real_selfConsistent_cut_le n pr Ucut
    (fun E => crossCut_subset_allEdges n _ _)
    (fun E E' hE' => (cutTFStep_selfConsistent r hr F hFr k E E' hE').2.2)
    Good Bad (Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))) (Real.exp_nonneg _) ?_
  intro E0 _ hdisj0 ⟨hMax0, hallT_card, hPT0⟩
  have hsc := fun E' hE' => cutTFStep_selfConsistent r hr F hFr k E0 E' hE'
  have hlayer_inv : ∀ E' ⊆ Ucut E0, ∀ z' ∈ endVertsF F, ∀ m ≤ tx p q,
      layerBSet p q n r z' (E0 ∪ E') m = layerBSet p q n r z' E0 m := by
    intro E' hE' z' hz' m hm
    have h := (hsc E' hE').1 z' hz' m hm
    rwa [Finset.sdiff_eq_self_of_disjoint hdisj0] at h
  have htrunk_inv : ∀ E' ⊆ Ucut E0, ∀ e' ∈ F, ∀ m ≤ k,
      trunkSetSym2 p q n r e' (E0 ∪ E') m = trunkSetSym2 p q n r e' E0 m := by
    intro E' hE' e' he' m hm
    have h := (hsc E' hE').2.1 e' he' m hm
    rwa [Finset.sdiff_eq_self_of_disjoint hdisj0] at h
  have hallT_inv : ∀ E' ⊆ Ucut E0, ∀ m ≤ k + 1,
      allUsedTF p q n r F (E0 ∪ E') m = allUsedTF p q n r F E0 m := by
    intro E' hE' m hm
    have hallB : allUsedBF p q n r F (E0 ∪ E') (tx p q + 1) = allUsedBF p q n r F E0 (tx p q + 1) := by
      simp only [allUsedBF]; congr 1
      refine Finset.biUnion_congr rfl fun z' hz' => Finset.biUnion_congr rfl fun l hl => ?_
      exact hlayer_inv E' hE' z' hz' l (by have := Finset.mem_range.mp hl; omega)
    cases m with
    | zero => exact hallB
    | succ m' =>
        simp only [allUsedTF]; rw [hallB]; congr 1
        refine Finset.biUnion_congr rfl fun e' he' => Finset.biUnion_congr rfl fun l hl => ?_
        exact htrunk_inv E' hE' e' he' l (by have := Finset.mem_range.mp hl; omega)
  set S_prev := allUsedTF p q n r F E0 k
  set S_cur := allUsedTF p q n r F E0 (k + 1)
  set A := privT p q n r F E0 e k
  set B := (S_cur \ S_prev) \ A
  set R := (slotT p q (k + 1)).image r
  set s := (Finset.univ \ (S_cur ∪ Xforb)).filter (fun w => ∀ u ∈ S_prev, s(w, u) ∉ E0)
  have hA_sub_front : A ⊆ S_cur \ S_prev := by
    intro v hv
    obtain ⟨hvL, hvNot⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1
    exact Finset.mem_sdiff.mpr ⟨(mem_allUsedTF_iff r F E0 (k + 1) v).mpr
      (Or.inr ⟨e, he, k, by omega, hvL⟩), hvNot⟩
  have hABR_sub : A ∪ B ∪ R ⊆ S_cur := by
    intro v hv
    simp only [Finset.mem_union] at hv
    rcases hv with (hvA | hvB) | hvR
    · exact (Finset.mem_sdiff.mp (hA_sub_front hvA)).1
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvB).1).1
    · rcases Finset.mem_image.mp hvR with ⟨i, _, rfl⟩
      rw [mem_allUsedTF_iff]
      exact Or.inl ((mem_allUsedBF_iff r F E0 (tx p q + 1) (r i)).mpr
        (Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))))
  let U : Fin n → Finset (Sym2 (Fin n)) := fun w => (A ∪ B ∪ R).image (fun v => s(w, v))
  have hU_sub_cut : ∀ w ∈ s, U w ⊆ Ucut E0 := by
    intro w hw e0 he0
    rcases Finset.mem_image.mp he0 with ⟨v, hv, rfl⟩
    have hwS : w ∈ Finset.univ \ S_cur := by
      have h1 := (Finset.mem_filter.mp hw).1
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ h)⟩
    have hwv : w ≠ v := fun h => (Finset.mem_sdiff.mp hwS).2 (h ▸ hABR_sub hv)
    refine (mem_crossCut_iff hwv).mpr (Or.inl ⟨hwS, ?_⟩)
    simp only [Finset.mem_union] at hv ⊢
    rcases hv with (hvA | hvB) | hvR
    · exact Or.inl (hA_sub_front hvA)
    · exact Or.inl (Finset.mem_sdiff.mp hvB).1
    · exact Or.inr hvR
  have hU : ∀ w ∈ s, U w ⊆ allEdges n := fun w hw => (hU_sub_cut w hw).trans (crossCut_subset_allEdges n _ _)
  have hdisj : (s : Set (Fin n)).PairwiseDisjoint U := by
    intro w1 hw1 w2 hw2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e0 he1 he2
    rcases Finset.mem_image.mp he1 with ⟨v1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨v2, hv2, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne h1.symm
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1).1).2
        (Finset.mem_union_left _ (h2 ▸ hABR_sub hv2))
  let P : Fin n → Finset (Sym2 (Fin n)) → Prop := fun w E =>
    (∃ a ∈ A, s(w, a) ∈ E) ∧ (∀ b ∈ B, s(w, b) ∉ E) ∧ (∀ c ∈ R, s(w, c) ∈ E)
  have hsub_ev : {G : SimpleGraph (Fin n) | Bad E0 (edgeFinset n G ∩ Ucut E0)} ⊆
      {G | ((s.filter (fun w => P w (edgeFinset n G ∩ U w))).card : ℝ) ≤
        cT p q (k + 1) * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ))} := by
    intro G hG
    dsimp only [Bad, Set.mem_ofPred_eq] at hG
    refine le_trans ?_ hG
    have hsubI : edgeFinset n G ∩ Ucut E0 ⊆ Ucut E0 := Finset.inter_subset_right
    have hsub_s : s.filter (fun w => P w (edgeFinset n G ∩ U w)) ⊆
        privT p q n r F (E0 ∪ (edgeFinset n G ∩ Ucut E0)) e (k + 1) \ Xforb := by
      intro w hw
      obtain ⟨hws, ⟨a, haA, hwa⟩, hB, hR⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwSX, hwClean⟩ := Finset.mem_filter.mp hws
      have hwnotS : w ∉ S_cur := fun h => (Finset.mem_sdiff.mp hwSX).2 (Finset.mem_union_left _ h)
      have hwnotX : w ∉ Xforb := fun h => (Finset.mem_sdiff.mp hwSX).2 (Finset.mem_union_right _ h)
      rw [Finset.mem_sdiff, privT, Finset.mem_filter, Finset.mem_sdiff, hallT_inv _ hsubI (k + 1) le_rfl]
      refine ⟨⟨⟨?_, hwnotS⟩, fun e' he' hne' hmem => ?_⟩, hwnotX⟩
      · induction e using Sym2.ind with
        | _ x y =>
          have hxF : x ∈ endVertsF F :=
            Finset.mem_biUnion.mpr ⟨s(x, y), he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left x y⟩⟩
          have hyF : y ∈ endVertsF F :=
            Finset.mem_biUnion.mpr ⟨s(x, y), he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right x y⟩⟩
          simp only [trunkSetSym2_mk]
          rw [trunkSet_succ_eq, Finset.mem_filter]
          refine ⟨Finset.mem_univ w, fun hused => hwnotS ?_, ?_, fun i hi => ?_⟩
          · rw [usedT1_eq_biUnion] at hused
            rw [mem_allUsedTF_iff]
            rcases Finset.mem_union.mp hused with huB | hbi
            · refine Or.inl ?_
              rw [mem_allUsedBF_iff]
              rcases Finset.mem_union.mp huB with hb2 | hbiB
              · rcases Finset.mem_union.mp hb2 with hr_m | hwxy
                · exact Or.inl (Finset.mem_union_left _ hr_m)
                · rcases Finset.mem_insert.mp hwxy with rfl | hwy
                  · rcases Finset.mem_biUnion.mp hxF with ⟨e0, he0, hxe0⟩
                    exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e0, he0, hxe0⟩))
                  · rw [Finset.mem_singleton.mp hwy]
                    rcases Finset.mem_biUnion.mp hyF with ⟨e0, he0, hye0⟩
                    exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e0, he0, hye0⟩))
              · rcases Finset.mem_biUnion.mp hbiB with ⟨m, hm, hvm⟩
                have hm_le : m ≤ tx p q := by have := Finset.mem_range.mp hm; omega
                rcases Finset.mem_union.mp hvm with hvx | hvy
                · exact Or.inr ⟨x, hxF, m, Finset.mem_range.mp hm, by rwa [hlayer_inv _ hsubI x hxF m hm_le] at hvx⟩
                · exact Or.inr ⟨y, hyF, m, Finset.mem_range.mp hm, by rwa [hlayer_inv _ hsubI y hyF m hm_le] at hvy⟩
            · rcases Finset.mem_biUnion.mp hbi with ⟨m, hm, hvm⟩
              have hm_le : m ≤ k := by have := Finset.mem_range.mp hm; omega
              have hinv := htrunk_inv _ hsubI s(x, y) he m hm_le
              simp only [trunkSetSym2_mk] at hinv
              exact Or.inr ⟨s(x, y), he, m, Finset.mem_range.mp hm, by simpa [trunkSetSym2_mk, hinv] using hvm⟩
          · refine ⟨a, ?_, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwa).1,
                hU_sub_cut w hws (Finset.mem_inter.mp hwa).2⟩)⟩
            have hinv := htrunk_inv _ hsubI s(x, y) he k le_rfl
            simp only [trunkSetSym2_mk] at hinv
            rw [hinv]
            have haT := (Finset.mem_sdiff.mp (Finset.mem_filter.mp haA).1).1
            simpa [trunkSetSym2_mk] using haT
          · have hri : r i ∈ R := Finset.mem_image_of_mem r hi
            have hmemI := hR (r i) hri
            exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hmemI).1,
              hU_sub_cut w hws (Finset.mem_inter.mp hmemI).2⟩)
      · induction e' using Sym2.ind with
        | _ x' y' =>
          simp only [trunkSetSym2_mk] at hmem
          rw [trunkSet_succ_eq, Finset.mem_filter] at hmem
          obtain ⟨_, _, ⟨b, hbT, hwb⟩, _⟩ := hmem
          have hinv := htrunk_inv _ hsubI s(x', y') he' k le_rfl
          simp only [trunkSetSym2_mk] at hinv
          rw [hinv] at hbT
          by_cases hbPrev : b ∈ S_prev
          · rcases Finset.mem_union.mp hwb with hwb0 | hwbI
            · exact hwClean b hbPrev hwb0
            · have hb_notR : b ∉ R := by
                intro h; rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩
                exact Finset.disjoint_left.mp (trunkSet_disjoint_usedB2 r x' y' E0 k) hbT
                  (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i))))
              obtain ⟨u1, hu1, u2, hu2, heq⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hwbI).2).2
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
              · rcases Finset.mem_union.mp hu2 with huF | huR
                · exact (Finset.mem_sdiff.mp huF).2 (h2 ▸ hbPrev)
                · exact hb_notR (h2 ▸ huR)
              · exact (Finset.mem_sdiff.mp hu1).2 (allUsedTF_mono p q n r F E0 (Nat.le_succ k) (h2 ▸ hbPrev))
          · have hbB : b ∈ B := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, hbPrev⟩, fun hbA => ?_⟩
              · rw [mem_allUsedTF_iff]
                exact Or.inr ⟨s(x', y'), he', k, by omega, by simpa [trunkSetSym2_mk] using hbT⟩
              · exact (Finset.mem_filter.mp hbA).2 s(x', y') he' hne' (by simpa [trunkSetSym2_mk] using hbT)
            have hmemU : s(w, b) ∈ U w :=
              Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_right _ hbB))
            have hmemCut : s(w, b) ∈ Ucut E0 := hU_sub_cut w hws hmemU
            rcases Finset.mem_union.mp hwb with hwb0 | hwbI
            · exact Finset.disjoint_right.mp hdisj0 hmemCut hwb0
            · exact hB b hbB (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwbI).1, hmemU⟩)
    exact_mod_cast Finset.card_le_card hsub_s
  refine (measureReal_mono hsub_ev (measure_ne_top _ _)).trans ?_
  have hAB : Disjoint A B := Finset.disjoint_sdiff
  have hR_sub_prev : R ⊆ S_prev := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact allUsedTF_mono p q n r F E0 (Nat.zero_le k)
      ((mem_allUsedBF_iff r F E0 (tx p q + 1) (r i)).mpr
        (Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))))
  have hAR : Disjoint A R := Finset.disjoint_left.mpr fun v hvA hvR =>
    (Finset.mem_sdiff.mp (hA_sub_front hvA)).2 (hR_sub_prev hvR)
  have hBR : Disjoint B R := Finset.disjoint_left.mpr fun v hvB hvR =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvB).1).2 (hR_sub_prev hvR)
  have hR_card : R.card = dT p q (k + 1) := by
    rw [Finset.card_image_of_injective _ hr, card_slotT hk]
  have hA_ge : cT p q k * (n : ℝ) ^ ((betaT p q k : ℝ) / (q : ℝ)) ≤ (A.card : ℝ) := by
    have h1 := hPT0 e he k le_rfl
    have hne_st : k ≠ st p q := by omega
    simp only [hne_st, ↓reduceIte, Finset.sdiff_empty] at h1
    exact h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hScur_pr : (S_cur.card : ℝ) * (pr : ℝ) ≤ 1 / 2 := by
    have hmul : (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ)) * (pr : ℝ) = (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) := by
      rw [hpr, ← Real.rpow_add hn_pos]; congr 1; ring
    have hmul1 : (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) = 1 := by
      rw [← Real.rpow_add hn_pos]; simp
    calc (S_cur.card : ℝ) * (pr : ℝ)
      _ ≤ (Cused p q M * (n : ℝ) ^ (((p : ℝ) - 1) / (q : ℝ))) * (pr : ℝ) :=
          mul_le_mul_of_nonneg_right hallT_card pr.2.1
      _ = Cused p q M * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) := by rw [mul_assoc, hmul]
      _ ≤ ((1 : ℝ) / 20 * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) * (n : ℝ) ^ (-((1 : ℝ) / (q : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 20 := by rw [mul_assoc, hmul1, mul_one]
      _ ≤ 1 / 2 := by norm_num
  have hA_pr : (A.card : ℝ) * (pr : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun v hv => (Finset.mem_sdiff.mp (hA_sub_front hv)).1)) pr.2.1).trans hScur_pr
  have hB_pr : (B.card : ℝ) * (pr : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun v hv => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1)) pr.2.1).trans hScur_pr
  have hX_le : (Xforb.card : ℝ) ≤ (n : ℝ) / 4 := by
    by_cases hst : k + 1 = st p q
    · simp only [Xforb, hst, ↓reduceIte]
      have hV_le : (VsetH2 p q n).card ≤ mVH2 p q n := by
        have h1 : (VsetH2 p q n).card ≤ (Finset.range (mVH2 p q n)).card := by
          refine Finset.card_le_card_of_injOn (fun v : Fin n => v.val) ?_ ?_
          · intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
          · intro u _ v _ h; exact Fin.ext h
        simpa using h1
      have hmV_le : (mVH2 p q n : ℝ) ≤ (1 : ℝ) / 4 * (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
        Nat.floor_le (by positivity)
      have hnpq_le : (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (n : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
          ((div_le_one (by exact_mod_cast (by omega : 0 < q))).mpr (by exact_mod_cast (by omega : p ≤ q)))
      have hcast : ((VsetH2 p q n).card : ℝ) ≤ (mVH2 p q n : ℝ) := by exact_mod_cast hV_le
      linarith
    · simp only [Xforb, hst, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
  have hs_ge : (n : ℝ) / 2 ≤ (s.card : ℝ) := by
    have hclean := card_cleanW_ge hp hpq hn E0 hMax0 S_cur Xforb hallT_card hX_le hbig
    refine hclean.trans ?_
    have hsub_c : (Finset.univ \ (S_cur ∪ Xforb)).filter (fun w => ∀ u ∈ S_cur, s(w, u) ∉ E0) ⊆ s := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hw1, fun u hu => hw2 u (allUsedTF_mono p q n r F E0 (Nat.le_succ k) hu)⟩
    exact_mod_cast Finset.card_le_card hsub_c
  have hsum : cT p q k / 8 * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)) ≤
      ∑ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real {G | P w (edgeFinset n G ∩ U w)} := by
    have heach_w : ∀ w ∈ s, (1 : ℝ) / 4 * (A.card : ℝ) * (pr : ℝ) ^ (dT p q (k + 1) + 1) ≤
        (SimpleGraph.binomialRandom (Fin n) pr).real {G | P w (edgeFinset n G ∩ U w)} := by
      intro w hw
      have hwS : w ∉ S_cur := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2 (Finset.mem_union_left _ h)
      have hwA : w ∉ A := fun h => hwS (hABR_sub (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hwB : w ∉ B := fun h => hwS (hABR_sub (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hwR : w ∉ R := fun h => hwS (hABR_sub (Finset.mem_union_right _ h))
      have hset_w : {G : SimpleGraph (Fin n) | P w (edgeFinset n G ∩ U w)} =
          {G | (∃ a ∈ A, s(w, a) ∈ edgeFinset n G) ∧ (∀ b ∈ B, s(w, b) ∉ edgeFinset n G) ∧
            (∀ c ∈ R, s(w, c) ∈ edgeFinset n G)} := by
        ext G; simp only [Set.mem_ofPred_eq, P, Finset.mem_inter]
        refine and_congr ?_ (and_congr ?_ ?_)
        · exact exists_congr fun a => and_congr_right fun ha =>
            ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha))⟩⟩
        · exact forall₂_congr fun b hb =>
            not_congr ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_right _ hb))⟩⟩
        · exact forall₂_congr fun c hc =>
            ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem _ (Finset.mem_union_right _ hc)⟩⟩
      rw [hset_w, prob_hit_avoid_all pr w A B R hwA hwB hwR hAB hAR hBR, hR_card]
      have h1 : (A.card : ℝ) * (pr : ℝ) / 2 ≤ 1 - (1 - (pr : ℝ)) ^ A.card :=
        one_sub_pow_ge_half_mul pr.2.1 pr.2.2 A.card hA_pr
      have h2 : (1 : ℝ) / 2 ≤ (1 - (pr : ℝ)) ^ B.card := by
        linarith [one_sub_pow_le_mul pr.2.1 pr.2.2 B.card]
      have hpow : (pr : ℝ) ^ (dT p q (k + 1) + 1) = (pr : ℝ) * (pr : ℝ) ^ (dT p q (k + 1)) := by rw [pow_succ']
      rw [hpow]
      have hmul12 : (1 : ℝ) / 4 * ((A.card : ℝ) * (pr : ℝ)) ≤
          (1 - (1 - (pr : ℝ)) ^ A.card) * (1 - (pr : ℝ)) ^ B.card := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) pr.2.1]
      have := mul_le_mul_of_nonneg_right hmul12 (pow_nonneg pr.2.1 (dT p q (k + 1)))
      linarith
    have hq_eq : (betaT p q k : ℝ) / (q : ℝ) +
        ((q : ℝ) - ((dT p q (k + 1) + 1 : ℕ) : ℝ) * (p : ℝ)) / (q : ℝ) =
        (betaT p q (k + 1) : ℝ) / (q : ℝ) := by
      have hnat := betaT_succ_eq hp hpq (k := k)
      have hr' : (betaT p q (k + 1) : ℝ) + ((dT p q (k + 1) + 1 : ℕ) : ℝ) * (p : ℝ) =
          (betaT p q k : ℝ) + (q : ℝ) := by exact_mod_cast hnat
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      field_simp; linarith
    calc cT p q k / 8 * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ))
      _ = (n : ℝ) / 2 * ((1 : ℝ) / 4 * (cT p q k * (n : ℝ) ^ ((betaT p q k : ℝ) / (q : ℝ))) *
            (pr : ℝ) ^ (dT p q (k + 1) + 1)) := by
          have h1 := n_mul_pr_pow (by omega) hn pr hpr (dT p q (k + 1) + 1)
          have h2 : (n : ℝ) ^ ((betaT p q k : ℝ) / (q : ℝ)) *
              ((n : ℝ) * (pr : ℝ) ^ (dT p q (k + 1) + 1)) =
              (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)) := by
            rw [h1, ← Real.rpow_add hn_pos, hq_eq]
          rw [← h2]; ring
      _ ≤ (s.card : ℝ) * ((1 : ℝ) / 4 * (A.card : ℝ) * (pr : ℝ) ^ (dT p q (k + 1) + 1)) := by
          refine mul_le_mul hs_ge ?_ ?_ (Nat.cast_nonneg _)
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_ge (by norm_num))
              (pow_nonneg pr.2.1 _)
          · exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (cT_pos _ _ _).le (by positivity)))
              (pow_nonneg pr.2.1 _)
      _ = ∑ _w ∈ s, (1 : ℝ) / 4 * (A.card : ℝ) * (pr : ℝ) ^ (dT p q (k + 1) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ s, (SimpleGraph.binomialRandom (Fin n) pr).real {G | P w (edgeFinset n G ∩ U w)} :=
          Finset.sum_le_sum heach_w
  have ha : cT p q (k + 1) * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)) ≤
      cT p q k / 8 * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)) / 2 := by
    unfold cT; rw [pow_succ]; ring_nf; exact le_rfl
  have hc := chernoff_lower_half_mu n pr s U hU hdisj P
    (cT p q (k + 1) * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)))
    (cT p q k / 8 * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ))) hsum
    (mul_nonneg (div_nonneg (cT_pos _ _ _).le (by norm_num)) (by positivity)) ha
  refine hc.trans (Real.exp_le_exp.mpr ?_)
  have hb1 : (1 : ℝ) ≤ (betaT p q (k + 1) : ℝ) := by exact_mod_cast (betaT_bounds hp (q := q) (k := k + 1)).1
  have hmono : (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤ (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (div_le_div_of_nonneg_right hb1 (Nat.cast_nonneg q))
  have hcT_mono : cT p q (st p q) ≤ cT p q k := by
    unfold cT
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  nlinarith [cT_pos p q (st p q), Real.rpow_nonneg (Nat.cast_nonneg n) ((1 : ℝ) / (q : ℝ))]

lemma prob_not_GoodPrivT_aux_le {p q n M : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (F : Finset (Sym2 (Fin n))) (hFM : F.card ≤ M) (hFdiag : ∀ e ∈ F, ¬ e.IsDiag)
    (hFr : ∀ e ∈ F, ∀ i, r i ∉ e)
    (hbig : 20 * Cused p q M ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :
    ∀ k ≤ st p q,
      (SimpleGraph.binomialRandom (Fin n) pr).real
        {G : SimpleGraph (Fin n) |
          GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
          GoodPrivB p q n r F (edgeFinset n G) (tx p q) ∧
          ¬ GoodPrivT p q n r F (edgeFinset n G) k} ≤
        (M : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)))
  | 0, _ => by
      have hsub : {G : SimpleGraph (Fin n) |
          GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
          GoodPrivB p q n r F (edgeFinset n G) (tx p q) ∧
          ¬ GoodPrivT p q n r F (edgeFinset n G) 0} ⊆
          ⋃ e ∈ F, {G | GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
            GoodPrivB p q n r F (edgeFinset n G) (tx p q) ∧
            (((privT p q n r F (edgeFinset n G) e 0) \
              (if 0 = st p q then VsetH2 p q n else ∅)).card : ℝ) ≤
              cT p q 0 * (n : ℝ) ^ ((betaT p q 0 : ℝ) / (q : ℝ))} := by
        intro G ⟨hMax, hAll, hPB, hnot⟩
        simp only [GoodPrivT, not_forall, not_le] at hnot
        obtain ⟨e, he, m, hm, hlt⟩ := hnot
        have hm0 : m = 0 := by omega
        subst hm0
        exact Set.mem_biUnion he ⟨hMax, hAll, hPB, le_of_lt hlt⟩
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_biUnion_finset_le F _).trans ?_)
      calc ∑ e ∈ F, _
        _ ≤ ∑ _e ∈ F, Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :=
            Finset.sum_le_sum fun e he =>
              prob_not_GoodPrivT_zero_elem_le hp hpq hcop hn hM pr hpr r hr F hFM hFdiag hFr hbig e he
        _ = (F.card : ℝ) * Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * ((0 + 1 : ℕ) : ℝ) * Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
            simp only [Nat.zero_add, Nat.cast_one, mul_one]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hFM) (Real.exp_nonneg _)
  | k + 1, hk => by
      have ih := prob_not_GoodPrivT_aux_le hp hpq hcop hn hM pr hpr r hr F hFM hFdiag hFr hbig k (by omega)
      have hsub : {G : SimpleGraph (Fin n) |
          GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
          GoodPrivB p q n r F (edgeFinset n G) (tx p q) ∧
          ¬ GoodPrivT p q n r F (edgeFinset n G) (k + 1)} ⊆
          {G | GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
            GoodPrivB p q n r F (edgeFinset n G) (tx p q) ∧
            ¬ GoodPrivT p q n r F (edgeFinset n G) k} ∪
          ⋃ e ∈ F, {G | GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
            GoodPrivT p q n r F (edgeFinset n G) k ∧
            (((privT p q n r F (edgeFinset n G) e (k + 1)) \
              (if k + 1 = st p q then VsetH2 p q n else ∅)).card : ℝ) ≤
              cT p q (k + 1) * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ))} := by
        intro G ⟨hMax, hAll, hPB, hnot⟩
        by_cases hPTk : GoodPrivT p q n r F (edgeFinset n G) k
        · refine Or.inr ?_
          simp only [GoodPrivT, not_forall, not_le] at hnot
          obtain ⟨e, he, m, hm, hlt⟩ := hnot
          have hmeq : m = k + 1 := by
            by_contra hne
            exact absurd (hPTk e he m (by omega)) (not_le_of_gt hlt)
          subst hmeq
          exact Set.mem_biUnion he ⟨hMax, hAll, hPTk, le_of_lt hlt⟩
        · exact Or.inl ⟨hMax, hAll, hPB, hPTk⟩
      have hstep : (SimpleGraph.binomialRandom (Fin n) pr).real
          (⋃ e ∈ F, {G | GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
            GoodPrivT p q n r F (edgeFinset n G) k ∧
            (((privT p q n r F (edgeFinset n G) e (k + 1)) \
              (if k + 1 = st p q then VsetH2 p q n else ∅)).card : ℝ) ≤
              cT p q (k + 1) * (n : ℝ) ^ ((betaT p q (k + 1) : ℝ) / (q : ℝ))}) ≤
          (M : ℝ) * Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
        refine (measureReal_biUnion_finset_le F _).trans ?_
        calc ∑ e ∈ F, _
          _ ≤ ∑ _e ∈ F, Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :=
              Finset.sum_le_sum fun e he =>
                prob_not_GoodPrivT_step_elem_le hp hpq hcop hn hM pr hpr r hr F hFM hFdiag hFr hbig k hk e he
          _ = (F.card : ℝ) * Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (M : ℝ) * Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hFM) (Real.exp_nonneg _)
      have hmain := (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (add_le_add ih hstep))
      have hcast : (M : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) +
          (M : ℝ) * Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) =
          (M : ℝ) * ((k + 1 + 1 : ℕ) : ℝ) * Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
        push_cast; ring
      linarith

/-- Combined per-family private witness lower bound:
under `GoodMaxDeg ∧ GoodAllLayers`, `GoodPrivT r F (st p q)` fails with probability at most
`(M * (2 * tx + st + 3)) * exp(-(cT p q (st p q) / 64) * n^{1/q})`. -/
theorem prob_not_GoodPrivT_le {p q n M : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (pr : I) (hpr : (pr : ℝ) = (n : ℝ) ^ (-((p : ℝ) / (q : ℝ))))
    (r : Fin (krH2 p q) → Fin n) (hr : Function.Injective r)
    (F : Finset (Sym2 (Fin n))) (hFM : F.card ≤ M) (hFdiag : ∀ e ∈ F, ¬ e.IsDiag)
    (hFr : ∀ e ∈ F, ∀ i, r i ∉ e)
    (hbig : 20 * Cused p q M ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :
    (SimpleGraph.binomialRandom (Fin n) pr).real
      {G : SimpleGraph (Fin n) |
        GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
        ¬ GoodPrivT p q n r F (edgeFinset n G) (st p q)} ≤
      (M : ℝ) * ((2 * tx p q + st p q + 3 : ℕ) : ℝ) *
        Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
  have hsub : {G : SimpleGraph (Fin n) |
      GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
      ¬ GoodPrivT p q n r F (edgeFinset n G) (st p q)} ⊆
      {G | GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
        ¬ GoodPrivB p q n r F (edgeFinset n G) (tx p q)} ∪
      {G | GoodMaxDeg p q n (edgeFinset n G) ∧ GoodAllLayers p q n (edgeFinset n G) ∧
        GoodPrivB p q n r F (edgeFinset n G) (tx p q) ∧
        ¬ GoodPrivT p q n r F (edgeFinset n G) (st p q)} := by
    intro G ⟨hMax, hAll, hnot⟩
    by_cases hPB : GoodPrivB p q n r F (edgeFinset n G) (tx p q)
    · exact Or.inr ⟨hMax, hAll, hPB, hnot⟩
    · exact Or.inl ⟨hMax, hAll, hPB⟩
  have h1 := prob_not_GoodPrivB_le hp hpq hcop hn hM pr hpr r hr F hFM hFr hbig (tx p q) le_rfl
  have h2 := prob_not_GoodPrivT_aux_le hp hpq hcop hn hM pr hpr r hr F hFM hFdiag hFr hbig (st p q) le_rfl
  have hcT_le_cB : cT p q (st p q) ≤ cB (tx p q) := by
    unfold cT
    have hcb1 : cB (tx p q) ≤ 1 / 8 := cB_le_one (tx p q)
    have hcb0 : 0 ≤ cB (tx p q) := (cB_pos _).le
    have h16 : ((1 : ℝ) / 16) ^ (st p q) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hexp_le : Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ≤
      Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) ((1 : ℝ) / (q : ℝ))])
  have h1' : 2 * (M : ℝ) * ((tx p q + 1 : ℕ) : ℝ) *
      Real.exp (-(cB (tx p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ≤
      2 * (M : ℝ) * ((tx p q + 1 : ℕ) : ℝ) *
        Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) :=
    mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hmain := (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (h1.trans h1') h2))
  have hcast : 2 * (M : ℝ) * ((tx p q + 1 : ℕ) : ℝ) *
        Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) +
      (M : ℝ) * ((st p q + 1 : ℕ) : ℝ) *
        Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) =
      (M : ℝ) * ((2 * tx p q + st p q + 3 : ℕ) : ℝ) *
        Real.exp (-(cT p q (st p q) / 64) * (n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) := by
    push_cast; ring
  linarith

end ShelahSpencerZeroOneLaw.H2UnivPriv
