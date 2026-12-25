/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:21:03 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Structures and their quotients from the tensor nerve -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open TensorNerve TensorNerve.Low TensorReassociation Cosimplicial
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

example (x : Aut F) :
    Cycle (automorphisms F) (oneAut F x) ↔
      Twisting.MonoidalBetween (inferInstance : F.Monoidal) inferInstance x.asIso :=
  Low.cycle_one F x

example : Quotient (Twisting.unitalSetoid F) ≃
    Cohomology (group_one_commutative F) (le_refl 1) := powerStructures F

example : CohomologyGroup (group_two_commutative C) (m := 1) (le_refl 2) ≃*
    (Twisting.TensorAut.forget (ofMonoidal C)).ker := powerKernel C

example : Twisting.Forms (ofMonoidal C) ≃
    Cohomology (group_two_commutative C) (le_refl 2) := powerForms C

#print axioms TensorNerve.Low.unary
#print axioms TensorNerve.Low.binary
#print axioms TensorNerve.Low.ternary
#print axioms TensorNerve.Low.quaternary
#print axioms TensorNerve.Low.twoIso
#print axioms TensorNerve.Low.threeIso
#print axioms TensorNerve.Low.fourIso
#print axioms TensorNerve.Low.oneAut
#print axioms TensorNerve.Low.twoAut
#print axioms TensorNerve.Low.threeAut
#print axioms TensorNerve.Low.fourAut
#print axioms TensorNerve.Low.unary_zero
#print axioms TensorNerve.Low.unary_one
#print axioms TensorNerve.Low.unary_two
#print axioms TensorNerve.Low.face10
#print axioms TensorNerve.Low.face11
#print axioms TensorNerve.Low.face12
#print axioms TensorNerve.Low.cycle_one
#print axioms TensorNerve.Low.binary_zero
#print axioms TensorNerve.Low.binary_three
#print axioms TensorNerve.Low.binary_one
#print axioms TensorNerve.Low.binary_two
#print axioms TensorNerve.Low.binary_face0
#print axioms TensorNerve.Low.binary_face1
#print axioms TensorNerve.Low.binary_face2
#print axioms TensorNerve.Low.binary_face3
#print axioms TensorNerve.Low.cycle_two
#print axioms TensorNerve.Low.gauge_two_iff
#print axioms TensorNerve.Low.secondEquiv
#print axioms TensorNerve.Low.structuresEquiv
#print axioms TensorNerve.Low.identityGroup
#print axioms TensorNerve.Low.kernelEquiv
#print axioms TensorNerve.Low.linearKernel
#print axioms TensorNerve.Low.mul4_first
#print axioms TensorNerve.Low.mul4_middle_pair
#print axioms TensorNerve.Low.mul4_last_pair
#print axioms TensorNerve.Low.triple_spec
#print axioms TensorNerve.Low.ternary_first
#print axioms TensorNerve.Low.ternary_face0
#print axioms TensorNerve.Low.ternary_face4
#print axioms TensorNerve.Low.ternary_face1
#print axioms TensorNerve.Low.ternary_face2
#print axioms TensorNerve.Low.ternary_face3
#print axioms TensorNerve.Low.cycle_three
#print axioms TensorNerve.Low.gauge_three_iff
#print axioms TensorNerve.Low.thirdEquiv
#print axioms TensorNerve.Low.formsEquiv
#print axioms Cosimplicial.GroupIso
#print axioms Cosimplicial.GroupIso.cycle_iff
#print axioms Cosimplicial.GroupIso.gauge_iff
#print axioms Cosimplicial.GroupIso.classes
#print axioms Cosimplicial.GroupIso.quotient
#print axioms TensorNerve.groupCoordinates
#print axioms TensorNerve.unitsCoordinates
#print axioms TensorNerve.diagramUnits
#print axioms TensorNerve.Low.powerStructures
#print axioms TensorNerve.Low.powerStructures_apply
#print axioms TensorNerve.Low.powerKernel
#print axioms TensorNerve.Low.powerForms
