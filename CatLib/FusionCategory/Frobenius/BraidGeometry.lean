/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:45:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProductSplitting
public import CatLib.FusionCategory.Frobenius.PureGeometry

/-! # The semisimplicity input in the original modular category -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Palcoux
open CategoryTheory DeligneTensorProduct Sphere FullFiber Disk.Slots
attribute [local instance] fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-- Ordinary braid representations on one repeated object in the original
modular category. Only the multiplicities of simple objects are tested. -/
def BraidSemisimplicity : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M), r.IsModular ℂ →
      BraidSplitting M

theorem pure_of_braid (ss : BraidSemisimplicity) : PureSemisimplicity := by
  intro M cat fus fin r hr
  have h := ss M r hr
  have hr' := reverse_splitting h
  apply braid_iff_pure.mp
  exact @DiskMap.product_splitting M M _ _ _
    (@BraidedFusionCategory.ofExisting ℂ _ M _ _ (reverseBraiding M)) h hr'

theorem central_bounds_of_braid_geometry (eg : ConfigurationIntegrality)
    (ss : BraidSemisimplicity) (det : BoundaryDetection) (per : CoherentPeriods) :
    AllCentralBounds :=
  central_bounds_of_pure_geometry eg (pure_of_braid ss) det per

end CatLib.Frobenius.Palcoux
