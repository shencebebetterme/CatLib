/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:10:04 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Endomorphisms of the twisted forgetful functor -/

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
  (x : (H ⊗[k] H)ˣ) (h : TwistEquation k x)
example : (transfer (Ground k) x h).IsEquivalence := inferInstance

example : letI := twistedBialgebra x h
    Cosimplicial.Tangent.AlgebraIso (Bar.algebra k (Twisted x))
      (TensorNerve.powerAlgebra (Change.twisted (Ground k) x h) k) :=
  tupleComparison x h

#print axioms TensorNerve.strings_equivalence
#print axioms TensorNerve.mapStrings
#print axioms TensorNerve.imageComp
#print axioms TensorNerve.extend_comp_image
#print axioms TensorNerve.restrictStrings_app
#print axioms TensorNerve.precompose
#print axioms TensorNerve.precomposePowers
#print axioms ModuleObjects.Diagonal.Bar.Change.inverse_equation
#print axioms ModuleObjects.Diagonal.Bar.Change.left_path
#print axioms ModuleObjects.Diagonal.Bar.Change.right_path
#print axioms ModuleObjects.Diagonal.Bar.Change.comparison_assoc
#print axioms ModuleObjects.Diagonal.Bar.Change.Form
#print axioms ModuleObjects.Diagonal.Bar.Change.transfer
#print axioms ModuleObjects.Diagonal.Bar.Change.inverseAction
#print axioms ModuleObjects.Diagonal.Bar.Change.intertwines
#print axioms ModuleObjects.Diagonal.Bar.Change.tensorIso
#print axioms ModuleObjects.Diagonal.Bar.Change.scalar_counits
#print axioms ModuleObjects.Diagonal.Bar.Change.left_scalar
#print axioms ModuleObjects.Diagonal.Bar.Change.right_scalar
#print axioms ModuleObjects.Diagonal.Bar.Change.scalarUnit
#print axioms ModuleObjects.Diagonal.Bar.Change.core
#print axioms ModuleObjects.Diagonal.Bar.Change.transfer_μ
#print axioms ModuleObjects.Diagonal.Bar.Change.transfer_ε
#print axioms ModuleObjects.Diagonal.Bar.Change.twisted
#print axioms ModuleObjects.Diagonal.Bar.Change.underlying
#print axioms ModuleObjects.Diagonal.Bar.Change.twisted_μ
#print axioms ModuleObjects.Diagonal.Bar.Change.twisted_ε
#print axioms ModuleObjects.Diagonal.Bar.Change.barComparison
#print axioms ModuleObjects.Diagonal.Bar.Change.tupleComparison
