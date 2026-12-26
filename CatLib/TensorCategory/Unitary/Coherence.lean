/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:31:14 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.Basic
public import CatLib.CategoryTheory.Dagger.Iso

/-! # Unitary constraints and whiskering -/
@[expose] public section
open CategoryTheory MonoidalCategory
namespace CatLib
universe v u

namespace UnitaryMonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [UnitaryMonoidalCategory C]

@[simp] theorem dagger_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) :
    dagger (X ◁ f) = X ◁ dagger f := by
  rw [← id_tensorHom, tensor_dagger, DaggerCategory.dagger_id, id_tensorHom]

@[simp] theorem dagger_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) :
    dagger (f ▷ Z) = dagger f ▷ Z := by
  rw [← tensorHom_id, tensor_dagger, DaggerCategory.dagger_id, tensorHom_id]

theorem dagger_associator (X Y Z : C) : dagger (α_ X Y Z).hom = (α_ X Y Z).inv :=
  associator_unitary X Y Z

theorem dagger_leftUnitor (X : C) : dagger (λ_ X).hom = (λ_ X).inv :=
  leftUnitor_unitary X

theorem dagger_rightUnitor (X : C) : dagger (ρ_ X).hom = (ρ_ X).inv :=
  rightUnitor_unitary X

end UnitaryMonoidalCategory
end CatLib
