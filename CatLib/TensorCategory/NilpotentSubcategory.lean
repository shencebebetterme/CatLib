/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Full monoidal subcategories of cyclically nilpotent categories.
-/
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.Equivalence.Tensor
public import CatLib.TensorCategory.FaithfulOfFusion
public import CatLib.TensorCategory.FusionSubcategory
public import CatLib.TensorCategory.GradingSimple
public import CatLib.TensorCategory.SubcategoryLift
public import CatLib.TensorCategory.Vec
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Transfer

@[expose] public section
open CatLib
/-! # Subcategories of cyclically nilpotent categories -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe x w v u

section TensorNonzero

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

include k in
/-- In a fusion category the tensor product of two non-zero objects is not zero: if
`X ⊗ Y` is zero and `Y` is not, the functor `- ⊗ Y` kills the coevaluation of `X` with a
dual, a morphism from the simple unit object to a direct sum of finitely many simple objects,
which is therefore zero, and then `X` is zero. -/
theorem not_isZero_tensor_of_isFusion [AdmitsFusion k C] {X Y : C} (hX : ¬ IsZero X)
    (hY : ¬ IsZero Y) : ¬ IsZero (X ⊗ Y) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have : HasKernels C := AdmitsLocallyFinite.hasKernels k C
  have : MonoidalPreadditive C := AdmitsMultitensor.monoidalPreadditive k
  let _ : RigidCategory C := AdmitsMultitensor.rigidCategory k C
  have : Simple (𝟙_ C) := AdmitsTensor.simple_unit k C
  intro h0
  have hunit : (tensorRight Y).map (𝟙 (𝟙_ C)) ≠ 0 := by
    intro h
    apply hY
    have h1 : IsZero (𝟙_ C ⊗ Y) := (IsZero.iff_id_eq_zero _).2 (by simpa using h)
    exact h1.of_iso (λ_ Y).symm
  have hzero : IsZero (((ᘁX) ⊗ X) ⊗ Y) := by
    refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) (α_ (ᘁX) X Y)
    rw [← MonoidalCategory.whiskerLeft_id, (IsZero.iff_id_eq_zero _).1 h0,
      MonoidalPreadditive.whiskerLeft_zero]
  have hη : (tensorRight Y).map (η_ (ᘁX) X) = 0 := hzero.eq_of_tgt _ _
  have hη0 : η_ (ᘁX) X = 0 :=
    HasSimpleBiproduct.eq_zero_of_map_eq_zero (CatLib.HasSimpleBiproducts.decompose ((ᘁX) ⊗ X))
      (tensorRight Y) hunit _ hη
  apply hX
  rw [IsZero.iff_id_eq_zero]
  have hz := ExactPairing.coevaluation_evaluation (ᘁX) X
  rw [hη0, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at hz
  calc 𝟙 X = (ρ_ X).inv ≫ ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (λ_ X).hom := by simp
    _ = 0 := by rw [← hz, zero_comp, comp_zero]

end TensorNonzero

end CatLib.TensorCategory
