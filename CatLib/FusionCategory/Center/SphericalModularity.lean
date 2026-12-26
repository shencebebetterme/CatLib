/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:17:23 +08:00
-/
module

public import CatLib.FusionCategory.Center.RibbonCenter
public import CatLib.Modular.NondegenerateSMatrix
public import CatLib.FusionCategory.Center.MugerNondegenerate
public import CatLib.FusionCategory.Center.RibbonGenerators
public import CatLib.TensorCategory.Ribbon.Hierarchy
import CatLib.QuantumTopology.CenterRibbon

/-! # Modularity of the spherical Drinfeld center

The ribbon structure induced by a spherical pivot has nonsingular S-matrix
by the modularity theorem for spherical centers and identification of the
induced pivot through the forgetful functor.
See EGNO, Corollary 8.20.14.
-/

@[expose] public section
noncomputable section
open CategoryTheory Matrix
namespace CatLib.FusionCenter
attribute [local instance] centerRigid
open scoped Classical
variable {C : Type*} [Category* C]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The canonical center ribbon is modular over any algebraically closed field of characteristic zero. -/
theorem centerRibbon_isModular_over (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [FusionCategory k C] (p : PivotalStructure C) (hs : p.IsSpherical) :
    letI := fusionCategory_center k C
    (ribbonCenterOfSpherical k p hs).IsModular k := by
  let := FusionCategory.center k C
  let := BraidedFusionCategory.ofExisting k (Center C)
  exact (QuantumTopology.modularCriterion k _).mp (QuantumTopology.centerModular k p hs)

/-- The canonical ribbon induced by a complex spherical pivot makes the Drinfeld center modular. -/
theorem centerRibbon_isModular [FusionCategory ℂ C] (p : PivotalStructure C) (hs : p.IsSpherical) :
    letI := fusionCategory_center ℂ C
    (ribbonCenterOfSpherical ℂ p hs).IsModular ℂ := centerRibbon_isModular_over ℂ p hs

end CatLib.FusionCenter

namespace CatLib.SphericalFusionCategory
attribute [local instance] FusionCenter.centerRigid

/-- The Drinfeld center with its induced ribbon and modular structure. -/
@[instance_reducible] def modularCenterOver (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [S : SphericalFusionCategory k C] : ModularFusionCategory k (Center C) := by
  let := FusionCategory.center k C
  let := BraidedFusionCategory.ofExisting k (Center C)
  let := PremodularCategory.ofRibbon k (centerRibbon k C)
  exact ModularFusionCategory.ofModular k (FusionCenter.centerRibbon_isModular_over k S.pivotal S.traceSpherical.isSpherical)

/-- The modular Drinfeld center over the complex numbers. -/
@[instance_reducible] def modularCenter (C : Type*) [Category* C] [SphericalFusionCategory ℂ C] :
    ModularFusionCategory ℂ (Center C) := modularCenterOver ℂ C

end CatLib.SphericalFusionCategory
