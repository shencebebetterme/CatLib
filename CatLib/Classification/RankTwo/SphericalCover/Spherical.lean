/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:27:31 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.SphericalCover.Fusion

/-! # Sphericity of the tautological pivotal structure -/

@[expose] public section
noncomputable section
namespace CatLib.RankTwo.SphericalCover

open CatLib.SphericalCover

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  [Fintype (SimpleClass C)] (h : Fintype.card (SimpleClass C) = 2)

attribute [local instance] Abelian.hasFiniteBiproducts canonicalMonoidal coverRigid canonicalAbelian coverMonoidalPreadditive coverFusion

/-- A self-duality downstairs intertwines each of its two uniform signed lifts
with the corresponding dual in the cover. -/
def uniformSelfDual (b : Bool) {X : C} (e : X ≅ Xᘁ) :
    uniform (rankTwoSelfDualExtension h) b X ≅ rightDual h (uniform (rankTwoSelfDualExtension h) b X) :=
  SelfDualSphericalization.uniformSelfDual (rankTwoSelfDualSimples h) b e

/-- All four simple lifts, and hence every object of the cover, are self-dual. -/
theorem cover_selfDual (A : Cover h) : Nonempty (A ≅ Aᘁ) :=
  SelfDualSphericalization.cover_selfDual (rankTwoSelfDualSimples h) A

/-- The normalized lifts form a spherical fusion category with their
tautological pivotal structure. -/
theorem coverPivotal_spherical : (coverPivotal h).IsSpherical :=
  fun A => FusionCenter.pivotalDimension_iso _ (cover_selfDual h A).some

/-- The pivotal dimension upstairs is the scalar quantum dimension
of the chosen lift downstairs. -/
theorem coverPivotal_dimension (A : Cover h) :
    FusionCenter.pivotalDimension ℂ (coverPivotal h) A = FusionCenter.quantumDimension ℂ A.lift.1.hom :=
  SelfDualSphericalization.coverPivotal_dimension (rankTwoSelfDualSimples h) A

end CatLib.RankTwo.SphericalCover
