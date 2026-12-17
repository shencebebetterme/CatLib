/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:28:44 +08:00
-/
import CatLib.AlgebraicGeometry.RigidOrbits

/-! Standalone client for the infinitesimal criterion for an actual group action. -/

open CatLib.Affine

variable {k A B G X : Type*} [Field k] [IsAlgClosed k]
  [CommRing A] [Algebra k A] [IsNoetherianRing A]
  [CommRing B] [Algebra k B] [IsDomain B] [Algebra.FiniteType k B]
  [Group G] [MulAction G X] (P : OrbitChart k A B (MulAction.orbitRel G X))

example (h : ∀ x, P.RigidAt x) : Finite (MulAction.orbitRel.Quotient G X) :=
  P.finite_quotient h

example (h : ∀ x, P.RigidAt x) (x : X) :
    @IsOpen X (pointTopology P.point) (MulAction.orbit G x) := P.isOpen_class h x

example (h : ∀ x, P.RigidAt x) (x y : X) :
    y ∈ MulAction.orbit G x ↔ RingHom.ker (P.orbitMap x) ≤ RingHom.ker (P.point y) :=
  P.rel_iff_ker_le (h x) (h y)

example [Algebra.FormallySmooth k B] (e : B →ₐ[k] k)
    (he : ∀ x, e.comp (P.orbitMap x) = P.point x)
    (ht : ∀ x, LiftsDualPoints (P.orbitMap x) e) :
    Finite (MulAction.orbitRel.Quotient G X) :=
  P.finite_quotient fun x => P.rigidAt_of_tangentSurjective (he x) (ht x).tangentSurjective

#print axioms IsEulerAt.graded
#print axioms IsEulerAt.le_pow
#print axioms HasTangentLifts.exists_euler
#print axioms HasTangentLifts.le_prime
#print axioms common_point_of_ker_eq
#print axioms tangentSurjective_iff_liftsDualPoints
#print axioms TangentSurjective.lift_small
#print axioms TangentSurjective.compatible_lifts
#print axioms TangentSurjective.formal_lift
#print axioms TangentSurjective.ker_le_pow
#print axioms OrbitChart.rigidAt_of_tangentSurjective
#print axioms OrbitChart.rigidAt_of_tangentLifts
#print axioms OrbitChart.minimalPrime
#print axioms OrbitChart.rel_iff_ker_le
#print axioms OrbitChart.finite_quotient
#print axioms OrbitChart.isClosed_class
#print axioms OrbitChart.isOpen_class
#print axioms OrbitChart.finite_representatives
