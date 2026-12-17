/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:55:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RelativeBar
public import CatLib.FusionCategory.Frobenius.Lemma24

/-! # The relative bar complex at points of full support

Over the local ring, Lemma 2.4 supplies the section needed for a
bimodule contraction of the entire relative augmented bar complex.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj DeligneTensorProduct
open BraidCoinvariants ColoredBraid RingExtension
open scoped ScalarExtension CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

namespace FullFiber
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M) (nd : IsMugerNondegenerate M)

local notation "F" => color ℂ (ofFusion ℂ M M)
local notation "Q" => (⨁ F)

include r nd

/-- The localized multiplication splits as a bimodule map, and the
relative bar complex admits a contraction respecting both actions. -/
theorem relativeBar (m : Ideal (InvariantAlgebra Q)) [m.IsMaximal] (ha : ¬ fullIdeal F ≤ m) :
    ∃ h : BaseColumns.GeneratedFreely Q (Localization.AtPrime m),
      letI := BaseColumns.monObj Q (Localization.AtPrime m) h
      let A := ofObj ℂ (Localization.AtPrime m) Q
      Hochschild.Bar.Contractible A (Bimod.regular (Mon.mk A)) := by
  obtain ⟨h, hs⟩ := lemma24 M r nd m ha
  let := BaseColumns.monObj Q (Localization.AtPrime m) h
  exact ⟨h, (Hochschild.Bar.contractible_iff_separable _).mpr hs⟩

end FullFiber
end CatLib.Frobenius
