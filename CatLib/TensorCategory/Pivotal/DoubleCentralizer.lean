/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Properties
/-
The double centralizer theorem for a family of simple objects with two-sided duals and a cyclic
trace.
-/
public import CatLib.TensorCategory.Pivotal.HaarDecomposition
public import CatLib.TensorCategory.Pivotal.ModularityCriterion
public import Mathlib.Data.Matrix.Mul

@[expose] public section
/-! # The double centralizer theorem for a family of simple objects -/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe v u

namespace Pivotal

section decomposition

variable {C : Type u} [Category.{v} C] [Preadditive C] {I : Type*} {X : I → C}

/-- An object isomorphic to a member of the family is a direct sum with one summand. -/
private def decompositionOfIso {Z : C} (i : I) (e : Z ≅ X i) : Decomposition X Z where
  n := 1
  idx _ := i
  ι _ := e.inv
  π _ := e.hom
  ι_π _ := e.inv_hom_id
  ι_π_ne j j' h := absurd (Subsingleton.elim j j') h
  total := by simp

/-- Transport of a decomposition along an isomorphism of the decomposed object. -/
private def decompositionCongr {Z Z' : C} (D : Decomposition X Z) (e : Z ≅ Z') :
    Decomposition X Z' where
  n := D.n
  idx := D.idx
  ι j := D.ι j ≫ e.hom
  π j := e.inv ≫ D.π j
  ι_π j := by simp [D.ι_π]
  ι_π_ne j j' h := by simp [D.ι_π_ne j j' h]
  total := by
    have h : ∑ j, (e.inv ≫ D.π j) ≫ D.ι j ≫ e.hom = e.inv ≫ (∑ j, D.π j ≫ D.ι j) ≫ e.hom := by
      simp [Preadditive.sum_comp, Preadditive.comp_sum]
    rw [h, D.total]
    simp

/-- A decomposition all of whose summands have their index in the finite set `K` is a
decomposition over the family restricted to `K`. -/
private def decompositionRestrict {Z : C} (D : Decomposition X Z) (K : Finset I)
    (h : ∀ j, D.idx j ∈ K) : Decomposition (fun i : K => X i) Z where
  n := D.n
  idx j := ⟨D.idx j, h j⟩
  ι := D.ι
  π := D.π
  ι_π := D.ι_π
  ι_π_ne := D.ι_π_ne
  total := D.total

end decomposition

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {k : Type*} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] {I : Type*} (X X' : I → C) (tr : ∀ A : C, (A ⟶ A) →ₗ[k] k)
  [∀ i, ExactPairing (X i) (X' i)] [∀ i, ExactPairing (X' i) (X i)]

/-- The killing identity for a subcategory, for arbitrary two-sided duals: let `K` be a finite
set of indices containing the unit, closed under duals, and such that the tensor product of two
members with index in `K` is a finite direct sum of members with index in `K`.  Then the sum of
the loops around `V` coloured by the members with index in `K`, weighted by their left
dimensions `d i`, absorbs the double braiding of `V` with `X u` for `u` in `K`.  No trace on
the category is involved. -/
theorem sum_smul_encircle_whiskerRight_comp_monodromy_of_finset (d : I → k)
    (hd : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = d i • 𝟙 (𝟙_ C))
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I)
    (hdual : ∀ i, Nonempty (X' i ≅ X (dual i)))
    (K : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (V : C) (u : I) (hu : u ∈ K) :
    (∑ i ∈ K, d i • encircle (X i) (X' i) V) ▷ X u ≫ (CatLib.doubleBraiding V (X u)).hom =
      (∑ i ∈ K, d i • encircle (X i) (X' i) V) ▷ X u := by
  have hdecK : ∀ y ∈ K, ∀ z ∈ K, Nonempty (Decomposition (fun i : K => X i) (X y ⊗ X z)) :=
    fun y hy z hz => by
      obtain ⟨D, hD⟩ := hKdec y hy z hz
      exact ⟨decompositionRestrict D K hD⟩
  have h := sum_encircle_whiskerRight_comp_monodromy_of_decomposition
    (fun i : K => X i) (fun i : K => X' i) (fun i : K => d i)
    (fun i => hd i) (fun i j hij => o fun h => hij (Subtype.ext h))
    (fun i => hs i) (fun i => hX i) ⟨⟨one, hone⟩, ⟨e1⟩⟩
    (fun i => ⟨decompositionOfIso (⟨dual i, hKdual i i.2⟩ : K) (hdual i).some⟩)
    (fun i => ⟨decompositionCongr (hdecK (dual i) (hKdual i i.2) i i.2).some
      (whiskerRightIso (hdual i).some (X i)).symm⟩)
    (X u) (fun j => hdecK u hu j j.2)
    (fun i => ⟨decompositionCongr (hdecK (dual i) (hKdual i i.2) u hu).some
      (whiskerRightIso (hdual i).some (X u)).symm⟩) V
  rw [Finset.sum_coe_sort K fun i => d i • encircle (X i) (X' i) V] at h
  exact h

section closure

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ i, ExactPairing (X' i) (X i)] in
/-- The centralizer of a set of indices is closed under duals. -/
theorem dual_mem_of_forall_monodromy_eq_id (dual : I → I)
    (hdual : ∀ i, Nonempty (X' i ≅ X (dual i))) (K : Finset I) (w : I)
    (hw : ∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i)) (i : I) (hi : i ∈ K) :
    (CatLib.doubleBraiding (X (dual w)) (X i)).hom = 𝟙 (X (dual w) ⊗ X i) :=
  CatLib.Centralizes.of_iso_left (hdual w).some
    (CatLib.Centralizes.dual_left (X := X w) (D := X' w) (hw i hi))

omit [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [∀ i, ExactPairing (X i) (X' i)]
  [∀ i, ExactPairing (X' i) (X i)] in
/-- The centralizer of a set of indices is closed under the decomposition of tensor products. -/
theorem idx_mem_of_forall_monodromy_eq_id (K : Finset I) (y z : I)
    (hy : ∀ i ∈ K, (CatLib.doubleBraiding (X y) (X i)).hom = 𝟙 (X y ⊗ X i))
    (hz : ∀ i ∈ K, (CatLib.doubleBraiding (X z) (X i)).hom = 𝟙 (X z ⊗ X i))
    (D : Decomposition X (X y ⊗ X z)) (j : Fin D.n) (i : I) (hi : i ∈ K) :
    (CatLib.doubleBraiding (X (D.idx j)) (X i)).hom = 𝟙 (X (D.idx j) ⊗ X i) :=
  CatLib.Centralizes.of_retract ⟨D.ι j, D.π j, D.ι_π j⟩
    (CatLib.Centralizes.tensor_left (hy i hi) (hz i hi))

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ i, ExactPairing (X i) (X' i)] [∀ i, ExactPairing (X' i) (X i)] in
/-- The unit member of the family centralizes every object, and is centralized by every
object. -/
theorem monodromy_one_eq_id (one : I) (e1 : X one ≅ 𝟙_ C) (V : C) :
    (CatLib.doubleBraiding (X one) V).hom = 𝟙 (X one ⊗ V) ∧ (CatLib.doubleBraiding V (X one)).hom = 𝟙 (V ⊗ X one) := by
  have h : (CatLib.doubleBraiding V (X one)).hom = 𝟙 (V ⊗ X one) :=
    CatLib.Centralizes.of_iso_right e1.symm (CatLib.Centralizes.unit_right _)
  exact ⟨CatLib.Centralizes.symm h, h⟩

end closure

end Pivotal
