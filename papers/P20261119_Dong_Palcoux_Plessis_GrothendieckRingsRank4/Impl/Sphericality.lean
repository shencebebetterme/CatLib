/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.Sphericality

/-! # Sphericality of rank-four complex fusion categories -/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

/-- Every complex fusion category of rank four admits a spherical structure
(the sphericality assertion of Theorem 3.1 in v2, Theorem 12.3 in v1).
The proof uses the canonical Galois action of the center of the
spherical cover and has no dependence on the Table 1 census. -/
theorem spherical_of_rank_four {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (rank : Fintype.card (SimpleClass C)=4) :
    AdmitsSphericalStructure C := by
  exact CatLib.RankFour.spherical_of_rank_four (by simpa only [Nat.card_eq_fintype_card] using rank)

end Papers.Rank4
