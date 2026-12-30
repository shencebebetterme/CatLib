/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 09:47:27 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenFusion
public import CatLib.Models.RankTwo.Tables
public import CatLib.Models.RankThree.Tables
public import CatLib.Models.RankFour.Catalog
public import CatLib.Models.RankFive.Tables
public import CatLib.Models.RankSix.Tables

/-! # Affine sl₂ fusion tables in the low-rank catalogs

The numbering of the adjoint table divides the highest weight by two. The equalities
identify based rings; the spin twists at level two are compared in SlTwo.LowLevels.
-/

@[expose] public section
namespace CatLib.SlTwo

theorem fibonacci_even_table : RankTwo.table 1 = evenTable 3 := by decide +kernel

theorem ising_table : RankThree.table .ising = table 2 := by decide +kernel

theorem repS3_table : RankThree.table .repS3 = evenTable 4 := by decide +kernel

theorem evenSU2Five_table : RankThree.table .evenSU2Five = evenTable 5 := by decide +kernel

/-- The full level-three and even level-six tables use the same permutation of weights. -/
def levelSixEvenLabels : Equiv.Perm (Fin 4) where
  toFun := ![0, 3, 1, 2]
  invFun := ![0, 2, 3, 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem levelThree_table :
    RankFour.Model.fibonacciTimesC2.table = (table 3).restrict levelSixEvenLabels.toEmbedding :=
  by decide +kernel

theorem levelSixEven_table : RankFour.Model.adjointSU2Level6.table = (evenTable 6).restrict levelSixEvenLabels.toEmbedding := by decide +kernel

/-- Catalog labels as indices of the even-weight table at level 7. -/
def levelSevenEvenLabels : Equiv.Perm (Fin 4) where
  toFun := ![0, 3, 2, 1]
  invFun := ![0, 3, 2, 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem levelSevenEven_table : RankFour.Model.adjointSU2Level7.table = (evenTable 7).restrict levelSevenEvenLabels.toEmbedding := by decide +kernel

theorem levelFour_table : RankFive.table .su2Level4 = table 4 := by decide +kernel

theorem levelEightEven_table : RankFive.table .adjointSU2Level8 = evenTable 8 := by decide +kernel

theorem levelNineEven_table : RankFive.table .adjointSU2Level9 = evenTable 9 := by decide +kernel

/-- Catalog labels as indices of the table at level 5. -/
def levelFiveLabels : Equiv.Perm (Fin 6) where
  toFun := ![0, 5, 1, 3, 2, 4]
  invFun := ![0, 2, 4, 3, 5, 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem levelFive_table : RankSix.table .m1_23 = (table 5).restrict levelFiveLabels.toEmbedding := by decide +kernel

/-- Catalog labels as indices of the even-weight table at level 10. -/
def levelTenEvenLabels : Equiv.Perm (Fin 6) where
  toFun := ![0, 5, 4, 3, 2, 1]
  invFun := ![0, 5, 4, 3, 2, 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem levelTenEven_table : RankSix.table .m1_24 = (evenTable 10).restrict levelTenEvenLabels.toEmbedding := by decide +kernel

/-- Catalog labels as indices of the even-weight table at level 11. -/
def levelElevenEvenLabels : Equiv.Perm (Fin 6) where
  toFun := ![0, 5, 4, 2, 3, 1]
  invFun := ![0, 5, 3, 4, 2, 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem levelElevenEven_table : RankSix.table .m1_34 = (evenTable 11).restrict levelElevenEvenLabels.toEmbedding := by decide +kernel

end CatLib.SlTwo
