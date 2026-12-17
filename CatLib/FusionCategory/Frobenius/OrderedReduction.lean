/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:12:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GodfardInputs
public import CatLib.FusionCategory.Frobenius.OrderedBoundary
public import CatLib.FusionCategory.Frobenius.OrderedPeriods

/-! # Vanishing from ordered genus-zero local systems -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere
open CategoryTheory MonoidalCategory Limits ArtinBraid DeligneTensorProduct ColoredBraid
open DualBlock FullFiber BraidPadding FusionCenter External
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M)

theorem high_of_pentagon (modular : r.IsModular ℂ) (split : Disk.Slots.BraidSplitting M)
    (sec : FiveChamber (ribbonTwistLevel r)) (inj : OrderedBoundary) : HighVanishing M r ∧ HighSemisimple M := by
  have rev := Disk.Slots.reverse_splitting split
  have ss : Disk.Slots.PureSplitting (FusionProduct ℂ M M) :=
    Disk.Slots.braid_iff_pure.mp (@DiskMap.product_splitting M M _ _ _
      (@BraidedFusionCategory.ofExisting ℂ _ M _ _ (reverseBraiding M)) split rev)
  have det : BoundaryDetection M r := by
    refine ⟨0,fun n w _ _ => ?_⟩
    let : FiniteDimensional ℂ (coefficients M r w) := inferInstanceAs
      (FiniteDimensional ℂ (Module.Dual ℂ (space (color ℂ (ofFusion ℂ M M)) w)))
    exact boundary_injection inj.colored (ribbonTwistLevel_pos r) (semisimple_of_pure M r w ss)
  have per : FiveCutPeriods M r := by
    refine ⟨0,fun n w _ _ => ?_⟩
    exact Hodge.five_of_pentagon (σ := onDiagonal M r w) (ribbonTwistLevel_pos r)
      sec (semisimple_of_pure M r w ss) _
  obtain ⟨geo,h⟩ := disks_of_cuts M r (cuts_of_pure M r ss det (coherent_of_five M r per))
  exact ⟨high_of_disks M r modular geo,h⟩

theorem high_of_splitting (modular : r.IsModular ℂ) (split : Disk.Slots.BraidSplitting M)
    (sec : OrderedForms) (inj : OrderedBoundary) : HighVanishing M r ∧ HighSemisimple M :=
  high_of_pentagon M r modular split (sec _ (ribbonTwistLevel_pos r)).five_chamber inj

theorem high_of_ordered (modular : r.IsModular ℂ) (pure : PureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary) : HighVanishing M r ∧ HighSemisimple M :=
  high_of_splitting M r modular (Disk.Slots.braid_iff_pure.mpr (pure M)) sec inj

end CatLib.Frobenius.Sphere

namespace CatLib.Frobenius.Palcoux
open CategoryTheory Sphere External

theorem proposition41_of_ordered (eg : ConfigurationIntegrality)
    (pure : PureBraids) (sec : OrderedForms) (inj : OrderedBoundary) : Proposition41 := by
  apply highPure_iff.mp
  intro M _ _ _ _ r hr
  let : BraidedFusionCategory ℂ M := @BraidedFusionCategory.ofExisting ℂ _ M _ _ _
  obtain ⟨van,ss⟩ := high_of_ordered M r hr pure sec inj
  exact high_characters M r eg van ss

end CatLib.Frobenius.Palcoux
