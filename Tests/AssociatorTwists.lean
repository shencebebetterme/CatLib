/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:56:45 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # The pentagon and the two equivalence relations -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Twisting
variable {C : Type*} [Category* C] {A : TensorReassociation C}

example [A.Coherent] (a : Aut (three A (𝟭 C))) :
    Pentagon (twisted a) ↔ face34 A a * face32 A a * face30 A a = face31 A a * face33 A a :=
  (threeCycle_iff a).symm

example [A.Coherent] : Forms A ≃ hThree A := hThreeEquiv A

example (S : Subgroup (ProductAut A)) :
    Quotient (Forms.equivalences S) ≃ Quotient (MulAction.orbitRel S (Forms A)) :=
  Forms.orbitEquiv S

example [MonoidalCategory C] (a : Aut (three (TensorReassociation.ofMonoidal C) (𝟭 C)))
    (h : ThreeCycle (TensorReassociation.ofMonoidal C) a) : MonoidalCategory C :=
  ofThreeCycle a h

#print axioms Twisting.pentagon_iff
#print axioms Twisting.longPath_diff
#print axioms Twisting.shortPath_diff
#print axioms Twisting.associatorDiff_mul
#print axioms Twisting.associatorDiff_injective
#print axioms Twisting.threeCycle_iff
#print axioms Twisting.threeCycle_inv_iff
#print axioms Twisting.associatorEquiv
#print axioms Twisting.pullAssociator_unique
#print axioms Twisting.pullStructure_comparison
#print axioms Twisting.associator_gauge_iff
#print axioms Twisting.related_iff
#print axioms Twisting.threeCycle_gauge
#print axioms Twisting.hThreeEquiv
#print axioms Twisting.Forms.carries_push
#print axioms Twisting.Forms.smul_eq_iff
#print axioms Twisting.Forms.stabilizer_eq_range
#print axioms Twisting.Forms.equivalentBy_iff
#print axioms Twisting.Forms.orbitEquiv
#print axioms Twisting.Forms.equivalentBy_top
#print axioms Twisting.Forms.equivalentBy_linear
#print axioms Twisting.twistedUnit_unique
#print axioms Twisting.related_iff_unital
#print axioms Twisting.ofThreeCycle
#print axioms Twisting.ofThreeCycle_hom
