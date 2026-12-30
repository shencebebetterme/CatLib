/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:53:51 +08:00
-/
module

public import CatLib.CategoryTheory.LinearAdjunction
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Adjunction.Limits

/-! # Additivity of both functors in an adjunction -/

@[expose] public section
namespace CatLib
open CategoryTheory Limits MonoidalCategory

/-- For functors between preadditive categories, finite products in the
target of the left adjoint make both functors additive. -/
theorem adjunction_additive {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasZeroObject D] [HasBinaryProducts D]
    {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R) : F.Additive ∧ R.Additive := by
  let := a.isRightAdjoint
  let := R.additive_of_preserves_binary_products
  exact ⟨a.left_adjoint_additive, inferInstance⟩

/-- A linear tensor adjunction identifies the morphisms from the unit
to a right-adjoint image with those to the original object. -/
noncomputable def LinearAdjunction.unitHomEquiv (k : Type*) [Semiring k]
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [MonoidalCategory C] [MonoidalCategory D] [Linear k C] [Linear k D]
    {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear k] {R : D ⥤ C}
    (a : F ⊣ R) (X : D) : (𝟙_ C ⟶ R.obj X) ≃ₗ[k] (𝟙_ D ⟶ X) :=
  (homEquiv k a (𝟙_ C) X).trans (Linear.homCongr k (Functor.Monoidal.εIso F).symm (Iso.refl X))

end CatLib
