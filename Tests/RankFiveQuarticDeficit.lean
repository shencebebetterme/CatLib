/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:59:12 +08:00
-/
module

import CatLib.Classification.RankFive.QuarticDeficit

/-! # Quartic descent without a prescribed group law or conductor bound -/

noncomputable section
open CatLib CategoryTheory CatLib.RankFive CatLib.IntrinsicSphericalization
open scoped CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [Fintype (SimpleClass (BalancedCover.Cover C))]
    [Fintype (signedGrothendieckRing C →+* ℂ)]
    {γ : ℂ ≃ₐ[ℚ] ℂ}

example (deg : Module.finrank ℚ (dimensionField C) = 4) : ¬ SignedDeficit C γ :=
  fun h => h.no_quartic deg

example (h : SignedDeficit C γ) : Module.finrank ℚ (dimensionField C) = 2 :=
  h.degree_cases.resolve_right h.no_quartic

#print axioms CatLib.RankFive.SignedDeficit.no_quartic
#print axioms CatLib.CharacterOrder.Represents.nat_residue
#print axioms CatLib.RankFive.QuarticDeficit.pair_square
#print axioms CatLib.RankFive.QuarticDeficit.mixed
#print axioms CatLib.RankFive.QuarticDeficit.ratio_norm
#print axioms CatLib.RankFive.QuarticDeficit.ratio_trace
