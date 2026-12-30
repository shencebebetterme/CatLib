/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:38:59 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Product
public import CatLib.CategoryTheory.Monoidal.PairRestrictions
public import CatLib.TensorCategory.Unitary.Functor

/-! # Unitary sections of the tensor product of two categories -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [DaggerCategory C] [DaggerCategory D]

instance UnitaryMonoidalCategory.prod [UnitaryMonoidalCategory C] [UnitaryMonoidalCategory D] :
    UnitaryMonoidalCategory (C × D) where
  tensor_dagger f g := Prod.ext (tensor_dagger f.1 g.1) (tensor_dagger f.2 g.2)
  associator_unitary X Y Z := (associator_unitary X.1 Y.1 Z.1).prod (associator_unitary X.2 Y.2 Z.2)
  leftUnitor_unitary X := (leftUnitor_unitary X.1).prod (leftUnitor_unitary X.2)
  rightUnitor_unitary X := (rightUnitor_unitary X.1).prod (rightUnitor_unitary X.2)

variable (C D)

theorem Unitary.sectL [UnitaryMonoidalCategory D] : Unitary.IsUnitary (Prod.sectL C (𝟙_ D)) where
  map _ := Prod.ext rfl (DaggerCategory.dagger_id _).symm
  unit := DaggerCategory.dagger_id _
  tensor _ _ := (IsUnitaryIso.refl _).prod (leftUnitor_unitary _)

theorem Unitary.sectR [UnitaryMonoidalCategory C] : Unitary.IsUnitary (Prod.sectR (𝟙_ C) D) where
  map _ := Prod.ext (DaggerCategory.dagger_id _).symm rfl
  unit := DaggerCategory.dagger_id _
  tensor _ _ := (leftUnitor_unitary _).prod (IsUnitaryIso.refl _)

variable {C D} [UnitaryMonoidalCategory C] [UnitaryMonoidalCategory D]

theorem PairInterchange.sectionSwap_unitary (X : C) (Y : D) :
    IsUnitaryIso (sectionSwap X Y) :=
  ((rightUnitor_unitary X).trans (leftUnitor_unitary X).symm).prod
    ((leftUnitor_unitary Y).trans (rightUnitor_unitary Y).symm)

end CatLib
