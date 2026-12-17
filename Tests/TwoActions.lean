/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:14:38 +08:00
-/
import CatLib.TwoCategory.Morita.Actions

/-! # Evaluation on actual module 2-categories -/

open CategoryTheory Bicategory MonoidalCategory CatLib CatLib.TwoCategory
open CatLib.TwoCategory.Morita

noncomputable section
universe w v u
variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [MultifusionCategory k A]
    {B : Type u} [Category.{v} B] [MultifusionCategory k B]
    (F : ModCat.{v,u} k A ⥤ᵖ ModCat.{v,u} k B)

example :
    letI : MonoidalRightAction A (F.obj (ModCat.regular k A)).carrier :=
      (imageAction k A F).rightAction
    BimoduleCategory B A (F.obj (ModCat.regular k A)).carrier :=
  (imageAction k A F).bimodule

open MonoidalRightAction in
example (m a : A) :
    letI := (imageAction k A (Pseudofunctor.id (ModCat.{v,u} k A))).rightAction
    m ⊙ᵣ a = m ⊗ a := rfl

example [IsBiequivalence F] : A ≌ EndMonoidal (F.obj (ModCat.regular k A)) :=
  tensorEquivalence k A F

example [IsBiequivalence F] : (tensorEquivalence k A F).functor.Monoidal := inferInstance

example [IsAlgClosed k] [CharZero k] [IsBiequivalence F] :
    Generates (F.obj (ModCat.regular k A)) := Morita.generates k A F

#print axioms Morita.Actions.loop
#print axioms Morita.Actions.rightAction
#print axioms Morita.Actions.bimodule
#print axioms Morita.rightTranslations
#print axioms Morita.tensorEquivalence
#print axioms Morita.generates
#print axioms Morita.imageAction_obj
