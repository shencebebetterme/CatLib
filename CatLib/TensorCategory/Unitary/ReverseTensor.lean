/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:01:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OppositeLinear
public import CatLib.CategoryTheory.Dagger.Positive
public import CatLib.TensorCategory.Unitary.Basic

/-! # Dagger structures for the reversed tensor product

Reversing tensor order keeps the dagger on each morphism space and
interchanges the two unit constraints.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [DaggerCategory C]

@[instance_reducible] def DaggerCategory.reverseTensor : DaggerCategory Cᴹᵒᵖ where
  dagger f := (dagger f.unmop).mop
  dagger_id X := Quiver.Hom.unmop_inj (DaggerCategory.dagger_id X.unmop)
  dagger_comp f g := Quiver.Hom.unmop_inj (DaggerCategory.dagger_comp f.unmop g.unmop)
  dagger_dagger f := Quiver.Hom.unmop_inj (DaggerCategory.dagger_dagger f.unmop)

attribute [local instance] DaggerCategory.reverseTensor

theorem UnitaryMonoidalCategory.reverseTensor [MonoidalCategory C] [UnitaryMonoidalCategory C] :
    UnitaryMonoidalCategory Cᴹᵒᵖ where
  tensor_dagger f g := Quiver.Hom.unmop_inj (tensor_dagger g.unmop f.unmop)
  associator_unitary X Y Z :=
    Quiver.Hom.unmop_inj (associator_unitary Z.unmop Y.unmop X.unmop).symm
  leftUnitor_unitary X := Quiver.Hom.unmop_inj (rightUnitor_unitary X.unmop)
  rightUnitor_unitary X := Quiver.Hom.unmop_inj (leftUnitor_unitary X.unmop)

variable [Preadditive C]

theorem DaggerLinear.reverseTensor [Linear ℂ C] [DaggerLinear C] : DaggerLinear Cᴹᵒᵖ where
  add f g := Quiver.Hom.unmop_inj (add f.unmop g.unmop)
  smul z f := Quiver.Hom.unmop_inj (smul z f.unmop)

theorem IsProperDagger.reverseTensor [IsProperDagger C] : IsProperDagger Cᴹᵒᵖ where
  eq_zero_of_dagger_comp_self f h :=
    Quiver.Hom.unmop_inj (eq_zero_of_dagger_comp_self f.unmop (congrArg Quiver.Hom.unmop h))

end CatLib
