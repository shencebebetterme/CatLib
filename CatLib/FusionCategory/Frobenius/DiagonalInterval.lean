/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:49:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagonalComparison
public import CatLib.FusionCategory.Frobenius.HighInterval
public import CatLib.FusionCategory.Frobenius.ProductSlide

/-! # The algebraic four-point vanishing argument for the diagonal colors

Take the product with reverse braiding and the twist induced from the
ribbon input. The geometric data needed for this implication are the
period identities and the action and translation formulas on each
four-point block.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FullFiber
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct ColoredBraid
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M) (nd : IsMugerNondegenerate M)
    {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (e : FusionProduct ℂ M M ≌ C) [e.functor.Linear ℂ] [e.functor.Braided] [e.inverse.Braided]
    {J : Type} [Fintype J] (σ : J ≃ SimpleClass M)
local notation "F" => color ℂ (ofFusion ℂ M M)

include nd in
theorem diagonal_intervals (p : PivotalStructure C) :
    Dilation.HighIntervals (modelColors F e σ) p
      (pulledTwist e.inverse (reverseProductTwist ℂ M r)) := by
  let := Functor.additive_of_preserves_binary_products e.functor
  exact Dilation.high_intervals _ p _
    (IsMugerNondegenerate.of_equivalence e.functor (reverseProduct_nondegenerate ℂ M nd))
    (model_twist F e σ _ (reverseProductTwist_colors ℂ M r))
    (model_full F e σ (diagonal_full M))
    (pulled_slides _ (product_slides ℂ M r))

end CatLib.Frobenius.FullFiber
