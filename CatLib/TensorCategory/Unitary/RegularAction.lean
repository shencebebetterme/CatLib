/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:52:13 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.Action
public import CatLib.TensorCategory.Unitary.ReverseTensor
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-! # The two regular actions of a unitary monoidal category -/

@[expose] public section
namespace CatLib.Unitary.Modules.DaggerAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (D : Type*) [Category* D] [MonoidalCategory D]
    [DaggerCategory D] [UnitaryMonoidalCategory D]

/-- The regular action by left tensoring. -/
theorem regularLeft : DaggerAction D D :=
  of_actionHom (fun ⦃_ _ _ _⦄ f g => tensor_dagger f g)
    (fun X Y m => associator_unitary X Y m) leftUnitor_unitary

attribute [local instance] monoidalOppositeLeftAction DaggerCategory.reverseTensor

/-- Right tensoring viewed as a left action of the reversed tensor category.
Its action associator is the inverse of the tensor associator. -/
theorem regularRight : DaggerAction Dᴹᵒᵖ D :=
  of_actionHom (fun ⦃_ _ _ _⦄ f g => tensor_dagger g f.unmop)
    (fun X Y m => (associator_unitary m Y.unmop X.unmop).symm) rightUnitor_unitary

end CatLib.Unitary.Modules.DaggerAction
