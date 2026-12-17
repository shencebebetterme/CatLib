/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:16:50 +08:00
-/
import CatLib.FusionCategory.Center.ActionObstructionCenter

/-! The coefficient action, the obstruction, and its action on comparison systems. -/

noncomputable section
open CategoryTheory CatLib CatLib.BraidedAutEquivClass
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {G : Type (max u v)} [Group G]

section Nondegenerate
attribute [local instance] Abelian.hasFiniteBiproducts
variable {B : Type (max u v)} [Category.{v} B] [BraidedFusionCategory k B]
  (ρ : G →* BraidedAutEquivClass k B) (nd : IsMugerNondegenerate B) (R : Representatives ρ)

example (g : G) (x : (Skeleton B)ˣ) (X : B) (h : x.val = toSkeleton X) :
    (invertibleCoefficients ρ g x).val = toSkeleton ((R.F g).obj X) :=
  R.invertibleCoefficients_val g x X h

example : invertibleObstruction₃ ρ nd = 0 ↔ Nonempty (Lift ρ) :=
  invertibleObstruction₃_eq_zero_iff_lift ρ nd

example (m n : R.Coherent) {j : G → G → (Skeleton B)ˣ}
    (hj : IsTwistedTwoCocycle (invertibleCoefficients ρ) j) :
    letI := m.invertibleTorsor nd
    hj.cohomologyClass +ᵥ Quotient.mk (Representatives.Coherent.isomorphism R) n =
      Quotient.mk (Representatives.Coherent.isomorphism R) (n.invertibleTwist nd hj) :=
  m.invertible_vadd_mk nd n hj
end Nondegenerate

section Center
variable {C : Type u} [Category.{v} C] [FusionCategory k C]
  (ρ : G →* BraidedAutEquivClass k (Center C))

example : groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 3 :=
  FusionCenter.obstruction₃ ρ

example : FusionCenter.obstruction₃ ρ = 0 ↔ Nonempty (Lift ρ) :=
  FusionCenter.obstruction₃_eq_zero_iff_lift ρ

example (R : Representatives ρ) (h : FusionCenter.obstruction₃ ρ = 0) :
    Nonempty (Quotient (Representatives.Coherent.isomorphism R) ≃
      groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2) :=
  FusionCenter.classification_of_vanishing R h
end Center

#print axioms CoefficientTransport.cohomology_mk
#print axioms CoefficientTransport.cohomology_two
#print axioms CoefficientTransport.cohomology_three
#print axioms Representatives.invertibleCoefficients_val
#print axioms monodromy_equivariant
#print axioms invertibleObstruction₃_eq
#print axioms invertibleObstruction₃_eq_zero_iff_lift
#print axioms Representatives.Coherent.invertibleClassification
#print axioms Representatives.Coherent.invertible_vadd_mk
#print axioms Representatives.Coherent.invertible_vsub_mk
#print axioms FusionCenter.obstruction₃_eq
#print axioms FusionCenter.obstruction₃_eq_zero_iff_lift
#print axioms FusionCenter.classification_of_vanishing
#print axioms FusionCenter.actionTorsor
