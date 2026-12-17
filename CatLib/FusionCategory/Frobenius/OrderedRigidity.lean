/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:02:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SphereSpectrum
public import CatLib.FusionCategory.Frobenius.FixedLift

/-! # Reducing the spectrum assertion to the ordered diagonal and rigid local systems -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere
open CategoryTheory MonoidalCategory Limits ArtinBraid DeligneTensorProduct ColoredBraid
open DualBlock FullFiber BraidPadding FusionCenter groupCohomology
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M) {n : ℕ} (w : Fin n → SimpleClass M)
local notation "Q" => color ℂ (ofFusion ℂ M M)
local notation "F" => SimpleClass.rep (C := M)
local notation "N" => ribbonTwistLevel r


open Constituent Boundary

/-- The ordered coefficient system in the boundary argument suffices
for semisimplicity on the original colored disk block. -/
theorem semisimple_of_ordered
    (ss : (pull (coefficients M r w) (orderedMap N w)).ρ.IsSemisimpleRepresentation) :
    Representation.IsSemisimpleRepresentation (firstAction F w) := by
  have fixed : FixedLift (coefficients M r w).ρ :=
    FixedLift.finite_cover (perm N (stabilizer w)) (orderedMap N w) (ordered_range N w).ge
      (fixedLift_of_semisimple ss)
  exact semisimple_of_adjoint (fixed.transport (dualDisk M w)
    (projection N (stabilizer w)) (projection_surjective N _) (dual_action M r w))

def OrderedSemisimple : Prop :=
  ∃ k : ℕ, ∀ (n : ℕ) (w : Fin n → SimpleClass M), (∀ i, k ≤ content w i) →
    (pull (coefficients M r w) (orderedMap N w)).ρ.IsSemisimpleRepresentation

theorem colored_semisimple (ss : OrderedSemisimple M r) : HighSemisimple M := by
  obtain ⟨k,h⟩ := ss
  exact ⟨k,fun n w hw => semisimple_of_ordered M r w (h n w hw)⟩

theorem characters_of_geometry (eg : ConfigurationIntegrality) (modular : r.IsModular ℂ)
    (geo : Geometry M r) (ss : OrderedSemisimple M r) : HighPureCharacters F :=
  high_characters M r eg (high_vanishing M r modular geo) (colored_semisimple M r ss)

end CatLib.Frobenius.Sphere

namespace CatLib.Frobenius.Palcoux
open CategoryTheory Sphere

/-- The ordered diagonal criterion for rigidity. -/
def OrderedGeometry : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M), r.IsModular ℂ →
      Geometry M r ∧ OrderedSemisimple M r

theorem proposition41_of_geometry (eg : ConfigurationIntegrality) (h : OrderedGeometry) :
    Proposition41 := by
  apply highPure_iff.mp
  intro M _ _ _ _ r hr
  let : BraidedFusionCategory ℂ M := @BraidedFusionCategory.ofExisting ℂ _ M _ _ _
  obtain ⟨geo,ss⟩ := h M r hr
  exact characters_of_geometry M r eg hr geo ss

theorem central_bounds_of_geometry (eg : ConfigurationIntegrality) (h : OrderedGeometry) :
    AllCentralBounds :=
  central_bounds_of_proposition41 (proposition41_of_geometry eg h)

end CatLib.Frobenius.Palcoux
