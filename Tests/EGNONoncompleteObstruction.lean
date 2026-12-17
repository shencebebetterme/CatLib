/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:20:17 +08:00
-/
import CatLib.FusionCategory.GoodReduction.NoLocalLift

open CatLib CatLib.LiftingExample CategoryTheory IsLocalRing
open CatLib.FusionMultiplicity.Rules

example : IsLocalRing Base := inferInstance
example : IsDomain Base := inferInstance
example : CharP Residue 7 := inferInstance
example : CharZero ℚ := inferInstance
example : Nonempty (FusionCategory Residue CategoryModel) := ⟨inferInstance⟩

example : Function.Surjective reduction ∧ RingHom.ker reduction = maximalIdeal Base ∧
    IsSplit Residue CategoryModel ∧ categoricalDimOfIso Residue doubleDualIso ≠ 0 ∧
    ¬ ∃ (P : RecouplingPresentation Residue CategoryModel) (A : P.rules.RigidForm Base),
      A.map reduction = P.form :=
  ⟨reduction_surjective,ker_reduction,counterexample⟩

#print axioms associatorCycle_coboundary
#print axioms IsAssociatorCocycle.cycle_pow_card
#print axioms reduction_surjective
#print axioms ker_reduction
#print axioms fraction_field
#print axioms cube_root
#print axioms carry_cocycle
#print axioms no_cocycle_lift
#print axioms no_pointed_lift
#print axioms dimension
#print axioms not_henselian
#print axioms not_complete
#print axioms PointedSlots.cocycle
#print axioms PointedSlots.vertex_assoc
#print axioms TwistedGradedVec.lineVertex_assoc
#print axioms PointedSlots.slot_count
#print axioms PointedSlots.recover
#print axioms no_recoupling_lift
#print axioms no_rigid_lift
#print axioms counterexample
