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

/-- Zero-based row numbers in Table 1 of version 2. In the printed table
the rows are sorted by multiplicity and then Frobenius–Perron dimension. -/
def tableOneIndex : Fin 15 ≃ Model where
  toFun := ![.kleinFour,.cyclicFour,.tambaraYamagamiC3,.fibonacciTimesC2,.repD10,
    .fibonacciSquared,.adjointSU2Level6,.evenPartSPrime,.adjointSU2Level7,.repA4,
    .haagerupH1,.evenPart2D2,.nearGroupC3Three,.adjointE8,.nearGroupC3Six]
  invFun
    | .kleinFour => 0 | .cyclicFour => 1 | .tambaraYamagamiC3 => 2 | .fibonacciTimesC2 => 3
    | .repD10 => 4 | .fibonacciSquared => 5 | .adjointSU2Level6 => 6 | .evenPartSPrime => 7
    | .adjointSU2Level7 => 8 | .repA4 => 9 | .haagerupH1 => 10 | .evenPart2D2 => 11
    | .nearGroupC3Three => 12 | .adjointE8 => 13 | .nearGroupC3Six => 14
  left_inv i := by fin_cases i <;> rfl
  right_inv m := by cases m <;> rfl

/-- Every rank-four fusion category has a unique row in the printed table. -/
theorem unique_table_one_row {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (rank : Fintype.card (SimpleClass C)=4) :
    ∃! i : Fin 15, (tableOneIndex i).Represents C := by
  obtain ⟨m,rep,unique⟩ := classification_of_rank_four rank
  refine ⟨tableOneIndex.symm m,by simpa using rep,fun i hi => ?_⟩
  exact tableOneIndex.injective ((unique _ hi).trans (tableOneIndex.apply_symm_apply m).symm)

end Papers.Rank4
