/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:39:32 +08:00
-/
import CatLib.FusionCategory.Grading.ProductAssociators

/-! # Transporting the third cohomology action on actual associators -/

open CategoryTheory CatLib CatLib.PicardMultiplication
noncomputable section
universe u
variable {k G : Type u} [Field k] [Group G] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {P Q : PicardMultiplication k G C} (j : P.ProductIso Q)

example (v : Q.HasReassociation) : Q.CoherentReassociation ≃ P.CoherentReassociation :=
  j.coherentEquiv v

example (v : Q.HasReassociation) (a : Q.CoherentReassociation) :
    j.associatorClassesEquiv v (CoherentReassociation.classOf a) =
      CoherentReassociation.classOf (j.pullCoherent a) :=
  j.associatorClassesEquiv_mk v a

example (a : Q.CoherentReassociation) (x : CoherentReassociation.Classes Q)
    (ξ : groupCohomology (trivialAssociatorCoefficients G kˣ) 3) :
    letI := a.torsor
    letI := (j.pullCoherent a).torsor
    let e := j.associatorClassesEquiv a.property.1.hasReassociation
    e (ξ +ᵥ x) = ξ +ᵥ e x := j.associatorClassesEquiv_vadd a ξ x

#print axioms ProductIso.pull_scale
#print axioms ProductIso.pull_pentagon_iff
#print axioms ProductIso.coherentEquiv
#print axioms ProductIso.tensorator_iff
#print axioms ProductIso.associatorClassesEquiv
#print axioms ProductIso.pullCoherent_twist
#print axioms ProductIso.associatorClassesEquiv_vadd
