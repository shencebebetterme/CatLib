/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:28:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PanelPentagon
public import CatLib.FusionCategory.Frobenius.BraidGeometry

/-! # Reduction to five-cut identities on the original colored representation -/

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


local notation "τ" => Equiv.symm (Fintype.equivFin (SimpleClass M))

def FiveCutPeriods : Prop :=
  ∃ l : ℕ, ∀ (n : ℕ) (w : Fin n → SimpleClass M), 5 ≤ n → (∀ i, l ≤ content w i) →
    Disk.FivePeriods τ (onDiagonal M r w)

theorem coherent_of_five (h : FiveCutPeriods M r) : CoherentPeriods M r := by
  obtain ⟨C,cat,fus,br,e,hl,⟨hb⟩,⟨hi⟩⟩ := exists_small_braided (FusionProduct ℂ M M)
  obtain ⟨l,per⟩ := h
  refine ⟨C,cat,fus,br,e,hl,hb,hi,l,?_⟩
  intro n w hn hw
  exact Disk.relations_of_five Q e τ N (onDiagonal M r w) (project_action M r w)
    (pulledTwist e.inverse (reverseProductTwist ℂ M r))
    (model_twist Q e τ _ (reverseProductTwist_colors ℂ M r))
    (ribbonTwistLevel_pos r) (per n w hn hw)

end CatLib.Frobenius.Sphere

namespace CatLib.Frobenius.Palcoux
open CategoryTheory Sphere

def FiveCutPeriods : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M), r.IsModular ℂ →
      Sphere.FiveCutPeriods M r

theorem central_bounds_of_five_cuts (eg : ConfigurationIntegrality)
    (ss : BraidSemisimplicity) (det : BoundaryDetection) (per : FiveCutPeriods) :
    AllCentralBounds :=
  central_bounds_of_braid_geometry eg ss det fun M _ _ _ r hr =>
    coherent_of_five M r (per M r hr)

end CatLib.Frobenius.Palcoux
