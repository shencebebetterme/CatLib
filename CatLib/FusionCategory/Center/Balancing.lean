/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Balancing

public import CatLib.FusionCategory.Center.DrinfeldIsomorphism

/-! # The tensor identity for the Drinfeld transformation -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CatLib
namespace CatLib.FusionCenter

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

section Center
variable {B : Type*} [Category* B] [MonoidalCategory B] [RigidCategory B]
attribute [local instance] centerRigid

/-- The canonical balancing on the center associated with a pivot on B. -/
def centerBraidingTwist (p : PivotalStructure B) : BraidingTwist (Center B) :=
  pivotalBraidingTwist (centerPivotal p)

theorem centerBraidingTwist_induced (p : PivotalStructure B) : CenterTwistInducedBy p (centerBraidingTwist p) :=
  centerTwistAut_induced p

end Center
end CatLib.FusionCenter
