/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:34:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PreparedActions

/-! # The geometric part of Proposition 4.1 from the two arithmetic actions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open CategoryTheory MonoidalCategory Limits ArtinBraid DeligneTensorProduct ColoredBraid
open DualBlock FullFiber BraidPadding FusionCenter groupCohomology Sphere Boundary
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M) {n : ℕ} (w : Fin n → SimpleClass M)
local notation "Q" => color ℂ (ofFusion ℂ M M)
local notation "N" => ribbonTwistLevel r
local notation "τ" => Equiv.symm (Fintype.equivFin (SimpleClass M))

theorem equipped (h : WeightedPentagons) : Equipped M r w := by
  let R := Cable.ofSlides (reverseProductTwist ℂ M r) (product_slides ℂ M r)
  exact Cable.prepared (F := Q) (onDiagonal M r w) (project_action M r w)
    (ribbonTwistLevel_pos r) R (reverseProductTwist_colors ℂ M r)
    (Cable.mixed_splitting h R)

/-- The restrictions of the actual diagonal coefficient system to all
nonempty four-disk partitions detect the global first cohomology. -/
theorem detection (h : WeightedPentagons) (a : WeightedOrdered N n) : DiskDetection M r w :=
  (disk_inputs M r w a (equipped M r w h)).2.1

theorem five (h : WeightedPentagons) (a : WeightedOrdered N n) :
    Disk.FivePeriods τ (onDiagonal M r w) :=
  (disk_inputs M r w a (equipped M r w h)).2.2.2

end Association

open CategoryTheory Sphere FusionCenter

def OrderedWeights : Prop :=
  ∀ r n, 0 < r → 0 < n → Association.WeightedOrdered r n

/-- The two-generator test is already part of an ordered action.
The one-strand instance suffices to extract the weighted word. -/
theorem OrderedWeights.pentagons (a : OrderedWeights) : WeightedPentagons := by
  intro ℓ _ κ p hp ne r hr U op one
  obtain ⟨D,t⟩ := a r 1 hr Nat.one_pos
  obtain ⟨f,m,σ,w⟩ := t ℓ κ p hp ne U op one
  exact ⟨f,m,w.coherent.pentagon,w.weighted⟩

theorem disk_rigidity (h : WeightedPentagons) (a : OrderedWeights) : Palcoux.DiskRigidity := by
  intro M _ _ _ r _
  exact Association.disk_geometry M r
    (fun n hn => a _ n (ribbonTwistLevel_pos r) (by omega))
    (fun _ _ w => Association.equipped M r w h)

theorem spectrum (eg : ConfigurationIntegrality) (h : WeightedPentagons) (a : OrderedWeights) :
    Palcoux.Proposition41 :=
  Palcoux.proposition41_of_disks eg (disk_rigidity h a)

theorem divisibility (eg : ConfigurationIntegrality) (h : WeightedPentagons) (a : OrderedWeights)
    (C : Type*) [Category* C] [FusionCategory ℂ C] : Divisibility C :=
  Palcoux.divisibility_of_proposition41 (spectrum eg h a) C

end CatLib.Frobenius.Growth
