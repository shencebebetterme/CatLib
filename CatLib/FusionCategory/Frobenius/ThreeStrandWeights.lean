/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:04:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjacentPairAction
public import CatLib.FusionCategory.Frobenius.MixedRibbonSplitting
public import CatLib.FusionCategory.Frobenius.CentralGeneratorSplitting
public import CatLib.FusionCategory.Frobenius.RemainingCenters

/-! # From weighted pentagons to all three-strand ribbon actions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External CategoryTheory MonoidalCategory FusionCenter Cable Disk Disk.Slots
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


attribute [local instance] Abelian.hasFiniteBiproducts FusionCategory.center centerRigid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

theorem WeightedPentagons.three (w : WeightedPentagons) {C : Type 1}
    [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) : ThreeSplitting C := by
  intro X S _
  refine adjoin_central _ adjacentPair total ?_ ?_ ?_
    (pair_split X S (repeated (mixed_splitting w r) X S))
  · intro U hi hz
    exact triple_generates U
      (by simpa only [adjacentPair,pairHom_second] using hi (FreeGroup.of 1))
      (by simpa only [adjacentPair,pairHom_first] using hi (FreeGroup.of 0)) hz
  · exact fun g => Subtype.ext (full_central g.val).eq
  refine ⟨ribbonTwistLevel r,ribbonTwistLevel_pos r,?_⟩
  apply LinearMap.ext
  intro v
  change v ≫ (ArtinBraid.action X (𝟙_ C) 3
    (BraidPadding.fullTwist 3 ^ ribbonTwistLevel r)).asIso.hom = v
  rw [BraidPadding.full_period r]
  exact Category.comp_id _

local instance centerBraided {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] :
    BraidedFusionCategory ℂ (Center C) := BraidedFusionCategory.ofExisting ℂ _

/-- This gives the entire center test without a restriction on dimension,
twist level or the structure of the fusion category. -/
theorem WeightedPentagons.center (w : WeightedPentagons) : RemainingCenterBraids := by
  intro C _ _ _ p hs
  let := SimpleClass.fintype ℂ (Center C)
  let r := ribbonCenterOfSpherical ℂ p hs
  exact fun _ _ _ _ _ _ _ => (three_iff_remaining_traces r).mp (w.three r)

end CatLib.Frobenius.Growth
