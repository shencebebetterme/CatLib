module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits

/-! # Colimit preservation by tensoring with a dualizable object

These instances expose the adjointness properties of the existing tensor
functors. In particular a rigid monoidal category satisfies the preservation
hypotheses for the bicategory of internal algebras whenever it has coequalizers.
-/

public section
namespace CatLib
open CategoryTheory MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C]

instance (priority := low) tensorLeft_isLeftAdjoint_of_leftDual (X : C) [HasLeftDual X] :
    (tensorLeft X).IsLeftAdjoint := (tensorLeftAdjunction (ᘁX) X).isLeftAdjoint

instance (priority := low) tensorRight_isLeftAdjoint_of_rightDual (X : C) [HasRightDual X] :
    (tensorRight X).IsLeftAdjoint := (tensorRightAdjunction X (Xᘁ)).isLeftAdjoint

end CatLib
