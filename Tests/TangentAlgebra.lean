/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:21:03 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # The differential, graded algebra and bracket -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Cosimplicial Cosimplicial.Tangent Simplicial
variable {R : Type*} [CommRing R] (E : CosimplicialObject (AlgCat R))

example (x y : (graded E).total) :
    totalD E (x*y) = totalD E x * y + parity E x * totalD E y := totalD_product E x y

example (x y : Z E 1) (h : CommutativeTo 1 E) :
    d E 1 (-(x.val*y.val)) = cup E rfl x.val y.val + cup E rfl y.val x.val :=
  symmetrized h x y

example (h : CommutativeTo 1 E) (x y : derivations h) (hy : project h y = 0) : ⁅x,y⁆ = 0 :=
  central_ideal h x y hy

example (h : CommutativeTo 1 E) :
    letI := lieRing h
    letI := lieAlgebra h
    H E 1 ≃ₗ⁅R⁆ (derivations h ⧸ inner h) := lieEquiv h

#print axioms Cosimplicial.Tangent.front
#print axioms Cosimplicial.Tangent.back
#print axioms Cosimplicial.Tangent.front_early
#print axioms Cosimplicial.Tangent.back_late
#print axioms Cosimplicial.Tangent.cup
#print axioms Cosimplicial.Tangent.cup_assoc
#print axioms Cosimplicial.Tangent.cup_one
#print axioms Cosimplicial.Tangent.one_cup
#print axioms Cosimplicial.Tangent.cup_early
#print axioms Cosimplicial.Tangent.cup_late
#print axioms Cosimplicial.Tangent.cup_meet
#print axioms Cosimplicial.Tangent.leibniz
#print axioms Cosimplicial.Tangent.cup_closed
#print axioms Cosimplicial.Tangent.cupZ_left
#print axioms Cosimplicial.Tangent.cupZ_right
#print axioms Cosimplicial.Tangent.cupH
#print axioms Cosimplicial.Tangent.cupH_cls
#print axioms Cosimplicial.Tangent.cupH_assoc
#print axioms Cosimplicial.Tangent.cupH_one
#print axioms Cosimplicial.Tangent.one_cupH
#print axioms Cosimplicial.Tangent.Homogeneous.total
#print axioms Cosimplicial.Tangent.Homogeneous.inc_mul
#print axioms Cosimplicial.Tangent.graded
#print axioms Cosimplicial.Tangent.cohomology
#print axioms Cosimplicial.Tangent.includeTerm_mul
#print axioms Cosimplicial.Tangent.includeClass_mul
#print axioms Cosimplicial.Tangent.totalD_square
#print axioms Cosimplicial.Tangent.totalD_product
#print axioms Cosimplicial.Tangent.one_cycle_iff
#print axioms Cosimplicial.Tangent.symmetrized
#print axioms Cosimplicial.Tangent.skew
#print axioms Cosimplicial.Tangent.commutator_closed
#print axioms Cosimplicial.Tangent.boundary_central
#print axioms Cosimplicial.Tangent.derivations
#print axioms Cosimplicial.Tangent.project_surjective
#print axioms Cosimplicial.Tangent.central_ideal
#print axioms Cosimplicial.Tangent.lieEquiv
#print axioms Cosimplicial.Tangent.project_lie
#print axioms TensorNerve.Low.oneAlg
#print axioms TensorNerve.Low.derivation_iff
