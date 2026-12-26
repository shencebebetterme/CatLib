/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:54:00 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GaloisPointed
public import CatLib.FusionCategory.Grading.NeutralDescentEquivalence
public import CatLib.FusionCategory.Finiteness.PointedDual

/-! # Group-theoretical neutral parts of graded centers -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
attribute [local instance] neutralFusionCategory centerRigid FusionCategory.center neutralCarriersFusion
local notation "E" => γ.neutralCarriers.FullSubcategory
local notation "B" => γ.Component 1

local instance rigidNeutralPointed : RigidCategory E := γ.neutralCarriersFusion.rigid

/-- The neutral central objects form a group-theoretical category whenever
the center of the unit component is pointed. -/
theorem groupTheoretical_neutral (hf : γ.IsFaithful)
    (pt : IsPointedTensorCategory (C := Center B)) :
    IsGroupTheoreticalFusion k E := by
  let := (γ.neutralRepresentationFullyFaithful hf).full
  let := (γ.neutralRepresentationFullyFaithful hf).faithful
  apply Deequivariantization.groupTheoretical_of_pointed_modules γ.neutralRepresentation
  let := γ.neutralDescentSource hf
  let e := γ.neutralCenterEquivalence hf
  exact (pointed_iff_of_monoidal_equivalence e.equiv).mpr pt

end CatLib.FusionGrading
