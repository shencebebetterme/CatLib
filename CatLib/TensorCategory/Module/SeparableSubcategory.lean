/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:13:40 +08:00
-/
module

public import CatLib.TensorCategory.Module.AlgebraObjects
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # Separable algebra objects supported in a full monoidal subcategory

The multiplication and its bimodule section restrict as soon as the
carrier belongs to the subcategory. This generalizes the construction
for the power envelope in `FiniteDepth.Separable` by Ce Shen.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] (P : ObjectProperty C)
    [P.IsMonoidal] {A : C} [MonObj A]

/-- The algebra structure on the same object in the subcategory. -/
@[instance_reducible] def restrictMonObj (h : P A) :
    MonObj (⟨A,h⟩ : P.FullSubcategory) where
  one := ObjectProperty.homMk η[A]
  mul := ObjectProperty.homMk μ[A]
  one_mul := by apply ObjectProperty.hom_ext; exact MonObj.one_mul A
  mul_one := by apply ObjectProperty.hom_ext; exact MonObj.mul_one A
  mul_assoc := by apply ObjectProperty.hom_ext; exact MonObj.mul_assoc A

theorem IsSeparableAlgebraObject.restrict (a : IsSeparableAlgebraObject A) (h : P A) :
    letI := restrictMonObj P h
    IsSeparableAlgebraObject (⟨A,h⟩ : P.FullSubcategory) := by
  let := restrictMonObj P h
  obtain ⟨s,⟨l,r⟩,t⟩ := a
  refine ⟨ObjectProperty.homMk s,⟨?_,?_⟩,?_⟩ <;> apply ObjectProperty.hom_ext
  · exact l
  · exact r
  · exact t

/-- Inclusion recovers the initial algebra, with the identity map on the carrier. -/
def restrictMonObjIso (h : P A) :
    letI := restrictMonObj P h
    P.ι.mapMon.obj (Mon.mk (⟨A,h⟩ : P.FullSubcategory)) ≅ Mon.mk A := by
  letI := restrictMonObj P h
  refine Mon.mkIso (Iso.refl A) ?_ ?_
  · change (𝟙 _ ≫ η[A]) ≫ 𝟙 A = η[A]
    simp
  · change (𝟙 _ ≫ μ[A]) ≫ 𝟙 A = (𝟙 A ⊗ₘ 𝟙 A) ≫ μ[A]
    simp

end CatLib
