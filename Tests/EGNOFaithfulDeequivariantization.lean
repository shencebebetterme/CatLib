/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:13:00 +08:00
-/
import CatLib.FusionCategory.Grading.FaithfulDeequivariantization
import CatLib.FusionCategory.Witt.OddLagrangian

/-! EGNO 9.13.2 and the odd-dimensional case of 9.13.8. -/
open CatLib CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (F : FDRep k G ⥤ C) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

open Deequivariantization in
example (nd : IsMugerNondegenerate C) :
    let et := functionAlgebra_connectedEtale F
    letI := et.1.1
    letI := RightModules.fusion k (algebra F).X et
    letI := SimpleClass.fintype k (Modules F)
    letI : RigidCategory (Modules F) := (RightModules.fusion k (algebra F).X et).rigid
    ∃ γ : FusionGrading k (Modules F) G, γ.IsFaithful :=
  (exists_faithful_grading F nd).imp fun _ h => h.1

#print axioms IsMugerNondegenerate.of_equivalence
#print axioms Deequivariantization.exists_faithful_grading
#print axioms groupTheoretical_of_selfCentralizing_of_odd_over
