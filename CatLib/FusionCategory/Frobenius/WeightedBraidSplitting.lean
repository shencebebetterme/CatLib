/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:41:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WeightedDiskGeometry
public import CatLib.FusionCategory.Frobenius.CenterSplitting
public import CatLib.FusionCategory.Frobenius.BraidInduction
public import CatLib.FusionCategory.Frobenius.UniformBraidLattice

/-! # Splitting in every degree from the diagonal arithmetic action -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


open CategoryTheory MonoidalCategory Limits ArtinBraid DeligneTensorProduct ColoredBraid
open DualBlock FullFiber FusionCenter Sphere Disk.Slots Boundary Constituent External
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

private theorem lift_on_range {G H V : Type} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V) (j : G →* H)
    (h : FixedLift (ρ.comp j)) : FixedLift (ρ.comp j.range.subtype) := by
  intro K x hx
  let L : Subrepresentation (ρ.comp j) := {
    toSubmodule := K.toSubmodule
    apply_mem_toSubmodule := fun g => K.apply_mem_toSubmodule (j.rangeRestrict g) }
  obtain ⟨y,hy,e⟩ := h L x (fun g => hx (j.rangeRestrict g))
  refine ⟨y,hy,?_⟩
  intro z
  obtain ⟨g,rfl⟩ := j.rangeRestrict_surjective z
  exact e g

/-- For a word of length n + 1, use the full ordered group on that word.
The invariant lift on the diagonal descends to its image. Bending the
stationary strand then gives splitting of the original n-strand action. -/
theorem pure_splitting (h : WeightedPentagons) (a : OrderedWeights)
    (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M) : PureSplitting M := by
  intro X S _ n
  apply pure_of_step
  intro w
  apply pureStep_semisimple M r w
  rw [Disk.Cuts.root_eq, ← ordered_range]
  apply lift_on_range
  exact fixedLift_of_semisimple (Association.disk_inputs M r w
    (a _ _ (ribbonTwistLevel_pos r) (Nat.succ_pos n)) (Association.equipped M r w h)).1

/-- Sphericalization and the center remove the ribbon hypothesis. -/
theorem pure_braids (h : WeightedPentagons) (a : OrderedWeights) : PureBraids := by
  apply pureBraids_iff_modular.mpr
  intro M _ _ r _ X S _ n _
  let := SimpleClass.fintype ℂ M
  exact pure_splitting h a M r X S n

/-- A single number field supports lattices for all palettes, all words
and all source objects, for each fixed braided fusion category. -/
theorem uniform_lattices (eg : Sphere.ConfigurationIntegrality)
    (h : WeightedPentagons) (a : OrderedWeights)
    (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] :
    Palcoux.UniformBraidLattices M :=
  Palcoux.corollary45 M (spectrum eg h a) (pure_braids h a)

end CatLib.Frobenius.Growth
