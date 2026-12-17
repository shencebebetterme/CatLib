/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:32:00 +08:00
-/
module

public import CatLib.NumberTheory.ProperUnitFiniteness

/-!
# The product inequality behind the unit equation theorem

For each place choose a coordinate of maximal absolute value. Replace that
coordinate form by the weighted sum. The new forms remain independent,
and on solutions the product of their absolute values times the projective
height is exactly one. The subspace theorem, if available for these places,
then gives a finite cover by homogeneous hyperplanes.

This isolates the arithmetic input used below. No subspace theorem is
postulated. See Evertse, *The Subspace Theorem*, and Bruillard, Ng,
Rowell and Wang, *Rank-finiteness for modular categories*, §3.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.UnitEquation

variable {K I V : Type*} [Field K] {G : Subgroup Kˣ}

/-- Linear forms in the coordinates supported on `s` have trivial common kernel. -/
def IndependentOn (s : Finset I) (L : I → I → K) : Prop :=
  ∀ z : I → K, (∀ i ∈ s, (∑ j ∈ s, L i j * z j) = 0) → ∀ i ∈ s, z i = 0

section Local

variable [DecidableEq I] {s : Finset I} {a : I → K} {i : I}

/-- Replace one of the coordinate projections by a linear form. -/
def replaceRow (a : I → K) (i j l : I) : K :=
  if j = i then a l else if l = j then 1 else 0

theorem replaceRow_apply (a z : I → K) (i : I) {j : I} (hj : j ∈ s) :
    (∑ l ∈ s, replaceRow a i j l * z l) =
      if j = i then ∑ l ∈ s, a l * z l else z j := by
  by_cases e : j = i
  · simp [replaceRow, e]
  · simp [replaceRow, e, ite_mul, hj]

theorem independentOn_replaceRow (hi : i ∈ s) (ha : a i ≠ 0) :
    IndependentOn s (replaceRow a i) := by
  intro z hz j hj
  have h (l : I) (hl : l ∈ s) (e : l ≠ i) : z l = 0 := by
    simpa only [replaceRow_apply a z i hl, ite_eq_right e] using hz l hl
  by_cases e : j = i
  · subst j
    have ht := hz i hi
    rw [replaceRow_apply a z i hi, ite_eq_left rfl, Finset.sum_eq_single_of_mem i hi
      (fun l hl e => by rw [h l hl e, mul_zero])] at ht
    exact (mul_eq_zero.mp ht).resolve_left ha
  · exact h j hj e

/-- The local product loses exactly the factor at the replaced coordinate. -/
theorem product_replaceRow (w : K → ℝ) (hw : w 1 = 1) (hi : i ∈ s) {z : I → K}
    (hz : ∑ j ∈ s, a j * z j = 1) :
    (∏ j ∈ s, w (∑ l ∈ s, replaceRow a i j l * z l)) * w (z i) =
      ∏ j ∈ s, w (z j) := by
  rw [← Finset.prod_erase_mul _ _ hi, replaceRow_apply a z i hi, ite_eq_left rfl, hz, hw, mul_one,
    ← Finset.prod_erase_mul _ (fun j => w (z j)) hi]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    obtain ⟨hji,hjs⟩ := Finset.mem_erase.mp hj
    rw [replaceRow_apply a z i hjs, ite_eq_right hji]

end Local

variable [Fintype V]

/-- The exponent-one case of the qualitative subspace theorem, restricted to
unit tuples. The condition is `H(x) ∏ᵥ ∏ᵢ |Lᵥᵢ(x)|ᵥ ≤ 1`. In the application
the weights are normalized infinite and finite places of a number field. -/
def SubspaceBound (G : Subgroup Kˣ) (I : Type*) (w : V → K → ℝ) : Prop :=
  ∀ (s : Finset I) (hs : 1 < s.card) (L : V → I → I → K),
    (∀ v, IndependentOn s (L v)) →
      ∃ H : Set (I → K), H.Finite ∧ ∀ x : I → G,
        (∏ v, (∏ i ∈ s, w v (∑ j ∈ s, L v i j * value x j)) *
          s.sup' (Finset.card_pos.mp (by omega)) (fun i => w v (value x i))) ≤ 1 →
        ∃ b ∈ H, (∃ i ∈ s, b i ≠ 0) ∧ ∑ i ∈ s, b i * value x i = 0

variable {w : V → K → ℝ}

/-- The product formula and the subspace inequality imply a finite union
of linear subspaces containing all solutions of each weighted unit equation. -/
theorem SubspaceBound.hyperplaneCover (bound : SubspaceBound G I w)
    (one : ∀ v, w v 1 = 1) (prod : ∀ z : G, (∏ v, w v z.val.val) = 1) :
    HyperplaneCover G I := by
  classical
  intro s hs a ha
  have hn : s.Nonempty := Finset.card_pos.mp (by omega)
  choose H hH h using fun p : V → s =>
    bound s hs (fun v => replaceRow a (p v).val)
      (fun v => independentOn_replaceRow (p v).property (ha _ (p v).property))
  refine ⟨⋃ p, H p, Set.finite_iUnion hH, fun x hx => ?_⟩
  choose i hi he using fun v => s.exists_mem_eq_sup' hn (fun i => w v (value x i))
  let p : V → s := fun v => ⟨i v, hi v⟩
  have hp : (∏ v, ∏ j ∈ s, w v (value x j)) = 1 := by
    rw [Finset.prod_comm]
    exact Finset.prod_eq_one fun j _ => prod (x j)
  have eq : (∏ v, (∏ j ∈ s, w v (∑ l ∈ s, replaceRow a (p v).val j l * value x l)) *
      s.sup' hn (fun j => w v (value x j))) = 1 := by
    refine Eq.trans (Finset.prod_congr rfl ?_) hp
    intro v _
    rw [he v]
    exact product_replaceRow (w v) (one v) (hi v) hx
  obtain ⟨b, hb, nz, hz⟩ := h p x eq.le
  exact ⟨b, Set.mem_iUnion.mpr ⟨p, hb⟩, nz, hz⟩

/-- The arithmetic implication from a small-product subspace estimate to
proper unit finiteness, with no assumptions on categorical realizations. -/
theorem SubspaceBound.finite_properUnitSolutions [Fintype I] (bound : SubspaceBound G I w)
    (one : ∀ v, w v 1 = 1) (prod : ∀ z : G, (∏ v, w v z.val.val) = 1) :
    (properUnitSolutions G I).Finite :=
  (bound.hyperplaneCover one prod).finite_properUnitSolutions

end CatLib.UnitEquation
