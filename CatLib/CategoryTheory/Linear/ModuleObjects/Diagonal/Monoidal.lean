/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:50:54 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Tensor
public import Mathlib.CategoryTheory.Monoidal.Transport


/-! # The monoidal category of internal left modules over a bialgebra
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k : Type*} [CommRing k]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {H : Type*} [Ring H] [Bialgebra k H]
open Coalgebra

@[instance_reducible] def operations : MonoidalCategoryStruct (ModuleObjects k H C) where
  tensorObj := tensor
  tensorUnit := unit k H C
  tensorHom := map
  whiskerLeft X _ _ f := map (𝟙 X) f
  whiskerRight f Y := map f (𝟙 Y)
  associator := associator
  leftUnitor := left
  rightUnitor := right

attribute [local instance] operations

/-- The diagonal action leaves every tensor operation unchanged under forgetting. -/
def inducing : Monoidal.InducingFunctorData (forget k H C) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq X _ _ f := by
    change (𝟙 X.obj ⊗ₘ hom f) = 𝟙 _ ≫ (X.obj ◁ hom f) ≫ 𝟙 _
    rw [id_tensorHom, id_comp, comp_id]
  whiskerRight_eq f Y := by
    change (hom f ⊗ₘ 𝟙 Y.obj) = 𝟙 _ ≫ (hom f ▷ Y.obj) ≫ 𝟙 _
    rw [tensorHom_id, id_comp, comp_id]
  tensorHom_eq f g := by
    change (hom f ⊗ₘ hom g) = 𝟙 _ ≫ (hom f ⊗ₘ hom g) ≫ 𝟙 _
    rw [id_comp, comp_id]
  associator_eq X Y Z := by
    change (α_ X.obj Y.obj Z.obj).hom = _
    simp
    change _ = 𝟙 _ ≫ (𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj) ≫ (α_ X.obj Y.obj Z.obj).hom
    simp
  leftUnitor_eq X := by
    change (λ_ X.obj).hom = _
    simp
    change _ = 𝟙 _ ≫ (𝟙 (𝟙_ C) ▷ X.obj) ≫ (λ_ X.obj).hom
    simp
  rightUnitor_eq X := by
    change (ρ_ X.obj).hom = _
    simp
    change _ = 𝟙 _ ≫ (X.obj ◁ 𝟙 (𝟙_ C)) ≫ (ρ_ X.obj).hom
    simp

/-- Tensor product via the coproduct and unit via the counit. -/
scoped instance monoidal : MonoidalCategory (ModuleObjects k H C) :=
  Monoidal.induced _ inducing

scoped instance forgetMonoidal : (forget k H C).Monoidal :=
  (Monoidal.fromInducedCoreMonoidal _ inducing).toMonoidal

variable (k H)

theorem forget_μ (X Y : ModuleObjects k H C) :
    CategoryTheory.Functor.LaxMonoidal.μ (forget k H C) X Y = 𝟙 (X.obj ⊗ Y.obj) := rfl

variable (C) in
theorem forget_ε : CategoryTheory.Functor.LaxMonoidal.ε (forget k H C) = 𝟙 (𝟙_ C) := rfl

end CatLib.ModuleObjects.Diagonal
