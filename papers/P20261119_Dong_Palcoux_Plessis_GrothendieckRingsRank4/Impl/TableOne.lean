/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Classification

/-! # Table 1 in the printed order of version 2 -/
@[expose] public section
namespace Papers.Rank4
open CatLib CatLib.RankFour CategoryTheory

export CatLib.RankFour (tableOneIndex)

/-- Every rank-four fusion category has a unique row in the printed table. -/
theorem unique_table_one_row {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (rank : Fintype.card (SimpleClass C)=4) :
    ∃! i : Fin 15, (tableOneIndex i).Represents C := by
  exact CatLib.RankFour.unique_table_one_row (by rwa [Nat.card_eq_fintype_card])

end Papers.Rank4
