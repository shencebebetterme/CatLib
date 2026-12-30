/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:28:30 +08:00
-/
module

import CatLib.TensorCategory.Module.Internal.Basic
import CatLib.CategoryTheory.MonoidalDual

/-! # One-sided duality and opposite module actions -/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction Opposite

universe u v w x y z

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]
  (D : Type w) [Category.{x} D] [MonoidalCategory D] (M : Type y) [Category.{z} M]

section Left

variable [LeftRigidCategory D] [MonoidalRightAction D M]

example (X : D) (m : M) :
    letI := MonoidalRightAction.leftActionOnOpposite D M
    X ⊙ₗ op m = op (m ⊙ᵣ (ᘁX : D)) := rfl

end Left

section Reverse

open MonoidalOpposite
attribute [local instance] endofunctorMonoidalCategory monoidalOppositeLeftAction
  monoidalOppositeRightAction

variable [MonoidalLeftAction C M] [MonoidalRightAction D M] (b : CatLib.BimoduleCategory C D M)

noncomputable example : b.leftTranslations.Monoidal := inferInstanceAs b.reverse.rightTranslations.Monoidal

example (X : C) (n : M) (Y : D) :
    (letI := b.reverse
     CatLib.BimoduleCategory.middleAssocIso (mop Y) n (mop X)) =
      (CatLib.BimoduleCategory.middleAssocIso X n Y).symm :=
  b.middleAssocIso_reverse X n Y

end Reverse

section Right

variable [RightRigidCategory C] [MonoidalLeftAction C M]

example (X : C) (m : M) :
    letI := MonoidalLeftAction.rightActionOnOpposite C M
    op m ⊙ᵣ X = op ((Xᘁ : C) ⊙ₗ m) := rfl

noncomputable example [LeftRigidCategory D] [MonoidalRightAction D M] [CatLib.BimoduleCategory C D M] :
    letI := MonoidalRightAction.leftActionOnOpposite D M
    letI := MonoidalLeftAction.rightActionOnOpposite C M
    CatLib.BimoduleCategory D C Mᵒᵖ := CatLib.BimoduleCategory.opposite C D M

example (F G : C ⥤ D) [F.Monoidal] [G.Monoidal]
    (a : LaxMonoidalFunctor.of F ⟶ LaxMonoidalFunctor.of G) : IsIso a :=
  LaxMonoidalFunctor.isIso_of_rightRigid a

end Right

#print axioms CategoryTheory.leftDualMonoidal
#print axioms CategoryTheory.rightDualMonoidal
#print axioms CatLib.BimoduleCategory.reverse
#print axioms CatLib.BimoduleCategory.opposite
#print axioms CatLib.isIso_app_of_pairing_compatibility
#print axioms CategoryTheory.LaxMonoidalFunctor.isIso_of_rightRigid
