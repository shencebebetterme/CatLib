/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Fusion
public import CatLib.TensorCategory.Ribbon.Spherical
public import CatLib.TensorCategory.Pivotal.Hierarchy

/-! # The ribbon structure of the center of a spherical fusion category -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace CatLib.FusionCenter

attribute [local instance] centerRigid

/-- The spherical pivot lifts to a ribbon whenever the center is fusion.
No characteristic hypothesis is needed for the lift. -/
def sphericalCenterRibbon (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]
    [IsFusionCategory k (Center C)]
    (p : PivotalStructure C) (h : p.IsSpherical) : RibbonStructure (Center C) :=
  ribbonOfSphericalPivot k (centerPivotal p) (centerPivotal_spherical h)

/-- The spherical pivot on a fusion category over an algebraically closed field
of characteristic zero gives its center the canonical ribbon structure. -/
def ribbonCenterOfSpherical (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]
    (p : PivotalStructure C) (h : p.IsSpherical) : RibbonStructure (Center C) := by
  let := fusionCategory_center k C
  exact sphericalCenterRibbon k p h

end CatLib.FusionCenter

namespace CatLib.SphericalFusionCategory

attribute [local instance] FusionCenter.centerRigid

/-- The canonical center ribbon determined by the chosen spherical pivot. -/
abbrev centerRibbon (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [S : SphericalFusionCategory k C] : RibbonStructure (Center C) :=
  FusionCenter.ribbonCenterOfSpherical k S.pivotal S.traceSpherical.isSpherical

end CatLib.SphericalFusionCategory
