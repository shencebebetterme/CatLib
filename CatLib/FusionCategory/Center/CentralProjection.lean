/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:15:13 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferCoefficient

/-! # Projection to the central tensor unit

The two projections of Etingof, Nikshych and Ostrik, §4 are defined
using perfect composition pairings. They are independent of the choice
of spherical structure, or of an inner product.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Semisimple
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 85000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (Z : Center C)

local instance simpleUnit (C : Type*) [Category* C] [FusionCategory ℂ C] :
    Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ

/-- Restrict a linear functional on the unit multiplicity space to
central vectors, then represent it by a central functional. -/
def projectFunctional : (Z.1 ⟶ 𝟙_ C) →ₗ[ℂ] (Z ⟶ 𝟙_ (Center C)) :=
  ((simplePairingEquiv ℂ (𝟙_ (Center C)) Z).symm.toLinearMap.comp
    ((Center.forget C).mapLinearMap ℂ (X := 𝟙_ (Center C)) (Y := Z)).dualMap).comp
      (simplePairing ℂ (𝟙_ C) Z.1)

/-- The transpose construction for maps out of the tensor unit. -/
def projectVector : (𝟙_ C ⟶ Z.1) →ₗ[ℂ] (𝟙_ (Center C) ⟶ Z) :=
  ((vectorEquiv Z).symm.toLinearMap.comp
    ((Center.forget C).mapLinearMap ℂ (X := Z) (Y := 𝟙_ (Center C))).dualMap).comp
      (vectorEquiv Z.1).toLinearMap

theorem pair_forget (v : 𝟙_ (Center C) ⟶ Z) (f : Z ⟶ 𝟙_ (Center C)) :
    pair v.f f.f = pair v f := by
  apply (pair_iff _ _).mpr
  exact (congrArg (fun a => (Center.forget C).map a) (pair_eq v f)).symm

theorem pair_projectFunctional (v : 𝟙_ (Center C) ⟶ Z) (f : Z.1 ⟶ 𝟙_ C) :
    pair v (projectFunctional Z f) = pair v.f f := by
  change simplePairingEquiv ℂ (𝟙_ (Center C)) Z
    ((simplePairingEquiv ℂ (𝟙_ (Center C)) Z).symm _) v = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem pair_projectVector (v : 𝟙_ C ⟶ Z.1) (f : Z ⟶ 𝟙_ (Center C)) :
    pair (projectVector Z v) f = pair v f.f := by
  change vectorEquiv Z ((vectorEquiv Z).symm _) f = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem projectFunctional_fixed (f : Z ⟶ 𝟙_ (Center C)) : projectFunctional Z f.f = f := by
  apply (simplePairingEquiv ℂ (𝟙_ (Center C)) Z).injective
  apply LinearMap.ext
  intro v
  change pair v (projectFunctional Z f.f) = pair v f
  rw [pair_projectFunctional,pair_forget]

theorem projectVector_fixed (v : 𝟙_ (Center C) ⟶ Z) : projectVector Z v.f = v := by
  apply (vectorEquiv Z).injective
  apply LinearMap.ext
  intro f
  rw [vectorEquiv_apply,vectorEquiv_apply,pair_projectVector,pair_forget]

end CatLib.FusionCenter
