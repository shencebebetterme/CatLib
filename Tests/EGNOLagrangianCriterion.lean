/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:06:25 +08:00
-/
import CatLib.FusionCategory.Witt.OddLagrangian

noncomputable section
open CatLib CategoryTheory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _

example : IsGroupTheoreticalFusion k C ↔ HasLagrangianRepresentation k (Center C) :=
  groupTheoretical_iff_lagrangianRepresentation k

example {D : Type*} [Category.{u} D] [BraidedFusionCategory k D] (nd : IsMugerNondegenerate D)
    (lag : HasLagrangianRepresentation k D) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (ω : G → G → G → kˣ)
      (h : IsAssociatorCocycle ω), Nonempty (LinearBraidedEquivalence k D (Center (TwistedGradedVec ω h))) :=
  lag.exists_pointedCenter k nd

#print axioms FusionImage.isLagrangianEmbedding_of_dim_sq
#print axioms Deequivariantization.representationAlgebra_lagrangian
#print axioms lagrangianRepresentation_iff_pointedCenter
#print axioms groupTheoretical_iff_lagrangianRepresentation
#print axioms groupTheoretical_of_selfCentralizing_of_odd
