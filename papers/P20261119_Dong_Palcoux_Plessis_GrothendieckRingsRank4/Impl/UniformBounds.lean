/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.UniformBounds

/-! # The dimension and coefficient bounds preceding the rank-four census -/
@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

/-- Theorem 5.1 of v2. The self-dual case uses the categorical dimension
bound before the pivotal search. The six dual-pair tables already have
explicit spectral bounds. -/
theorem rank_four_uniform_bounds {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (rank : Fintype.card (SimpleClass C)=4) :
    fusionGlobalFPDim (C:=C) ℂ < 3600 ∧
      ∀ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 59 := by
  exact CatLib.RankFour.rank_four_uniform_bounds (by rwa [Nat.card_eq_fintype_card])

end Papers.Rank4
