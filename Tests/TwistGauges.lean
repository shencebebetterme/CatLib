/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:10:04 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Evaluating the twist and the gauge on actual modules -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open ModuleObjects.Diagonal ModuleObjects.Diagonal.Bar
open ModuleObjects.Diagonal.Bar.Change
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]

example (x : Twist k H) :
    TensorNerve.Low.powerStructures (ModuleObjects.forget k H (Ground k))
      (Quotient.mk _ (structureAt x.val x.property.1)) = twistClass x :=
  normalized_class x

example {x y : (H ⊗[k] H)ˣ} (hx : TwistEquation k x) (hy : TwistEquation k y)
    (a : Hˣ) (e : (a.val ⊗ₜ[k] a.val) * x.val = y.val * Bialgebra.comulAlgHom k H a.val)
    (X : Modules k H) : (gaugeEquiv hx hy ⟨a,e⟩).val.hom.app X = (X.ρ a.val).asHom :=
  gaugeEquiv_app hx hy a e X

#print axioms ModuleObjects.Diagonal.Bar.Change.unaryOperator
#print axioms ModuleObjects.Diagonal.Bar.Change.unaryOperator_app
#print axioms ModuleObjects.Diagonal.Bar.Change.binaryOperator
#print axioms ModuleObjects.Diagonal.Bar.Change.binaryOperator_tmul
#print axioms ModuleObjects.Diagonal.Bar.Change.binaryOperator_app
#print axioms ModuleObjects.Diagonal.Bar.Change.structureAt
#print axioms ModuleObjects.Diagonal.Bar.Change.twisting_operator
#print axioms ModuleObjects.Diagonal.Bar.Change.twisting_cocycle
#print axioms ModuleObjects.Diagonal.Bar.Change.structure_class
#print axioms ModuleObjects.Diagonal.Bar.Change.normalized_class
#print axioms ModuleObjects.Diagonal.Bar.Change.unitsAction
#print axioms ModuleObjects.Diagonal.Bar.Change.unitsAction_app
#print axioms ModuleObjects.Diagonal.Bar.Change.external_faithful
#print axioms ModuleObjects.Diagonal.Bar.Change.monoidal_iff
#print axioms ModuleObjects.Diagonal.Bar.Change.gaugeEquiv
#print axioms ModuleObjects.Diagonal.Bar.Change.gaugeEquiv_app
