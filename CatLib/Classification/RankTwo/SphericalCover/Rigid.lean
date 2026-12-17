/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:27:31 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.CategoryTheory.Monoidal.Duality.Evaluation

public import CatLib.Classification.RankTwo.SphericalCover.Dual

/-! # Rigid duals and pivotal structure of the sphericalization -/

@[expose] public section
noncomputable section
namespace CatLib.RankTwo.SphericalCover

open CatLib.SphericalCover

open CategoryTheory CategoryTheory.MonoidalCategory CatLib

set_option backward.isDefEq.respectTransparency false

export CatLib.FusionCenter (doubleDual_evaluation lift_dual_cap)


variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  [Fintype (SimpleClass C)] (h : Fintype.card (SimpleClass C) = 2)

attribute [local instance] canonicalMonoidal

/-- The ambient cups and caps give the exact pairing in the cover. -/
@[instance_reducible] def rightDualPairing (A : Cover h) : ExactPairing A (rightDual h A) :=
  SelfDualSphericalization.rightDualPairing (rankTwoSelfDualSimples h) A

@[instance_reducible] def coverRightRigid : RightRigidCategory (Cover h) :=
  SelfDualSphericalization.coverRightRigid (rankTwoSelfDualSimples h)

attribute [local instance] coverRightRigid

/-- The lift itself yields the canonical isomorphism with its double dual. -/
def bidualIso (A : Cover h) : A ≅ (doubleDual (Cover h)).obj A :=
  SelfDualSphericalization.bidualIso (rankTwoSelfDualSimples h) A

@[instance_reducible] def coverRigid : RigidCategory (Cover h) :=
  SelfDualSphericalization.coverRigid (rankTwoSelfDualSimples h)

end CatLib.RankTwo.SphericalCover
