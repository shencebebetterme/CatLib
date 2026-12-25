/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:42:22 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Normalized representatives of second cohomology on all modules -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open ModuleObjects.Diagonal ModuleObjects.Diagonal.Bar
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]

example (z : H₂ k H) : ∃ x : Twist k H, twistClass x = z :=
  twistClass_surjective z

example : Quotient (twistSetoid k H) ≃ H₂ k H := twistEquiv k H

#print axioms Cosimplicial.middle_degeneracy
#print axioms Cosimplicial.degeneracies
#print axioms Cosimplicial.NormalTwo
#print axioms Cosimplicial.normalTwo_iff
#print axioms Cosimplicial.normal_gauge
#print axioms Cosimplicial.normal_gauge_iff
#print axioms Cosimplicial.adjustment
#print axioms Cosimplicial.exists_normal_two
#print axioms Cosimplicial.representative_normal
#print axioms ModuleObjects.Diagonal.Bar.ternary
#print axioms ModuleObjects.Diagonal.Bar.lastPair
#print axioms ModuleObjects.Diagonal.Bar.firstPair
#print axioms ModuleObjects.Diagonal.Bar.firstDelta
#print axioms ModuleObjects.Diagonal.Bar.lastDelta
#print axioms ModuleObjects.Diagonal.Bar.firstEps
#print axioms ModuleObjects.Diagonal.Bar.lastEps
#print axioms ModuleObjects.Diagonal.Bar.binary_zero
#print axioms ModuleObjects.Diagonal.Bar.binary_one
#print axioms ModuleObjects.Diagonal.Bar.binary_two
#print axioms ModuleObjects.Diagonal.Bar.binary_three
#print axioms ModuleObjects.Diagonal.Bar.binary_firstEps
#print axioms ModuleObjects.Diagonal.Bar.binary_lastEps
#print axioms ModuleObjects.Diagonal.Bar.TwistEquation
#print axioms ModuleObjects.Diagonal.Bar.Normalized
#print axioms ModuleObjects.Diagonal.Bar.binary_cycle
#print axioms ModuleObjects.Diagonal.Bar.binary_normal
#print axioms ModuleObjects.Diagonal.Bar.gauge_equation
#print axioms ModuleObjects.Diagonal.Bar.binary_gauge
#print axioms ModuleObjects.Diagonal.Bar.normal_binary_gauge
#print axioms ModuleObjects.Diagonal.Bar.Twist
#print axioms ModuleObjects.Diagonal.Bar.H₂
#print axioms ModuleObjects.Diagonal.Bar.twist_normalization
#print axioms ModuleObjects.Diagonal.Bar.twistClass
#print axioms ModuleObjects.Diagonal.Bar.twistClass_eq
#print axioms ModuleObjects.Diagonal.Bar.twistClass_surjective
#print axioms ModuleObjects.Diagonal.Bar.twistEquiv
