/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:06:21 +08:00
-/
import papers.P1960_Watts_AdditiveFunctors.Main

/-! # The three equivalences and uniqueness of extensions at the regular module -/

noncomputable section
open CatLib
open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
variable (R S : Type u) [Ring R] [Ring S]

example : (Watts.cocontinuousProperty R (ModuleCat.{u} S)).FullSubcategory ≌
    ModuleObjects ℤ Rᵐᵒᵖ (ModuleCat.{u} S) :=
  Watts.tensorEquivalence R _

example : (ModuleObjects ℤ Sᵐᵒᵖ (ModuleCat.{u} R))ᵒᵖ ≌
    (Watts.continuousProperty S (ModuleCat.{u} R)).FullSubcategory :=
  Watts.covariantEquivalence S _

example : ModuleObjects ℤ S (ModuleCat.{u} R) ≌
    (Watts.continuousProperty S (ModuleCat.{u} R)ᵒᵖ).FullSubcategory :=
  Watts.contravariantEquivalence S _

-- No preservation hypothesis on the second functor.
example (F G : ModuleCat.{u} R ⥤ ModuleCat.{u} S) (h : Watts.Cocontinuous F)
    (α : F ⟶ G) (e : α.app (Watts.regular R) = 0) : α = 0 :=
  Watts.natTrans_ext h e

#print axioms Watts.yoneda_app
#print axioms Watts.yonedaFullyFaithful
#print axioms Watts.contravariantEquivalence
#print axioms Watts.coyoneda_app
#print axioms Watts.coyonedaFullyFaithful
#print axioms Watts.covariantEquivalence
#print axioms Watts.natTrans_ext
#print axioms Watts.existsUnique_extension
#print axioms Watts.evaluation
#print axioms Watts.evaluationFullyFaithful
#print axioms Watts.evaluationIso
#print axioms Watts.tensorEquivalence
