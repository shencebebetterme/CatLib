/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:27:31 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.SphericalCover.Monoidal

public import CatLib.FusionCategory.Sphericalization.Rigid

/-! # The dual lift in the canonical sphericalization

The natural comparison on a simple and its contragredient agree on the
dual, by self-duality. Finite direct sums propagate this equality to
all objects. Taking the inverse transpose of a normalized lift therefore
yields the normalized lift on its dual. -/

@[expose] public section
noncomputable section

namespace CatLib.RankTwo.SphericalCover

open CatLib.SphericalCover

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits CatLib

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  [Fintype (SimpleClass C)] (h : Fintype.card (SimpleClass C) = 2)

include h in
/-- Rank two is a special case of the cover for self-dual simple objects. -/
theorem rankTwoSelfDualSimples : SelfDualSphericalization.SelfDualSimples C := fun i => object_selfDual ℂ h i.rep

/-- The canonical comparison on a dual object is the inverse transpose on the object. -/
theorem extension_mate (X : C) :
    (rankTwoSelfDualExtension h).hom.app (Xᘁ : C) =
      rightAdjointMate ((rankTwoSelfDualExtension h).inv.app X) :=
  SelfDualSphericalization.comparison_mate (rankTwoSelfDualSimples h) X

/-- The contragredient normalized lift. -/
def rightDual (A : Cover h) : Cover h :=
  SelfDualSphericalization.rightDual (rankTwoSelfDualSimples h) A

theorem rightDual_component (A : Cover h) :
    (rightDual h A).lift.1.hom = rightAdjointMate A.lift.1.inv :=
  SelfDualSphericalization.rightDual_component (rankTwoSelfDualSimples h) A

end CatLib.RankTwo.SphericalCover
