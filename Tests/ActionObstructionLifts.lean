/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:25:51 +08:00
-/
import CatLib.FusionCategory.Center.ActionObstructionLifts

/-! Clients using actual braided actions with varying representatives. -/

noncomputable section
open CategoryTheory CatLib CatLib.BraidedAutEquivClass
universe u v
variable {k : Type*} [Field k] {G : Type (max u v)} [Group G]

section General
variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  [Preadditive B] [Linear k B] {ρ : G →* BraidedAutEquivClass k B}

example (R : Representatives ρ) :
    Quotient (Representatives.Coherent.isomorphism R) ≃ LiftClasses ρ := R.realizationEquiv

example (L M : Lift ρ) (h : L.Isomorphic M) :
    ∃ u : L.representatives.Change M.representatives, u.Square L.comparisons M.comparisons ∧
      ∀ X, (u.iso 1).hom.app X ≫ M.unitIso.hom.app X = L.unitIso.hom.app X :=
  (L.isomorphic_iff M).mp h

example (L M : Lift ρ) {j : G → G → TensorIdentityAut B}
    (hj : IsTwistedTwoCocycle (coefficients ρ) j) :
    letI := L.torsor
    hj.cohomologyClass +ᵥ Quotient.mk (Lift.isomorphism ρ) M =
      Quotient.mk (Lift.isomorphism ρ) (M.twist hj) :=
  L.vadd_mk M hj
end General

section Center
variable [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C] [FusionCategory k C]
  {ρ : G →* BraidedAutEquivClass k (Center C)}

example (L : Lift ρ) : LiftClasses ρ ≃
    groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2 :=
  FusionCenter.liftClassification L

example (h : FusionCenter.obstruction₃ ρ = 0) :
    Nonempty (LiftClasses ρ ≃ groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2) :=
  FusionCenter.liftClassification_of_vanishing h

example (h : FusionCenter.obstruction₃ ρ = 0) (L : Lift ρ)
    {j : G → G → (Skeleton (Center C))ˣ} (hj : IsTwistedTwoCocycle (invertibleCoefficients ρ) j) :
    letI := FusionCenter.liftTorsor h
    hj.cohomologyClass +ᵥ Quotient.mk (Lift.isomorphism ρ) L =
      Quotient.mk (Lift.isomorphism ρ) (FusionCenter.twistLift L hj) :=
  FusionCenter.liftTorsor_vadd_mk h L hj
end Center

#print axioms Lift.isomorphic_iff
#print axioms Lift.onRepresentatives_isomorphic
#print axioms Representatives.realizationEquiv
#print axioms Lift.classification
#print axioms Lift.torsor
#print axioms Lift.twist_comparison
#print axioms Lift.vadd_mk
#print axioms Lift.invertibleClassification
#print axioms Lift.invertibleTwist_comparison
#print axioms Lift.invertible_vadd_mk
#print axioms FusionCenter.liftClassification
#print axioms FusionCenter.liftClassification_of_vanishing
#print axioms FusionCenter.liftTorsor
#print axioms FusionCenter.liftTorsor_vadd_mk
