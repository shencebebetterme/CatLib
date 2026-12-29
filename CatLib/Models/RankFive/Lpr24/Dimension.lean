/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:22:35 +08:00
-/
module

public import CatLib.Models.RankFive.Tables
public import CatLib.FusionRing.Table.NaturalCharacter

/-! # Dimensions of the non-self-dual table of order twenty-four

Both the recoupling model and the obstruction to a braiding use these
dimensions. They depend only on the fusion table.
-/

@[expose] public section
namespace CatLib.RankFive.Lpr24

def dimension (a : Fin 5) : ℕ := ![1, 1, 2, 3, 3] a

theorem table_character :
    (table .lpr24).DimensionCharacter (fun i => (dimension i : ℝ)) :=
  .of_nat (by decide +kernel)

theorem table_global : (table .lpr24).globalFPDim = 24 := by
  simpa using table_character.global_eq_nat (m := 24) (by decide +kernel)

end CatLib.RankFive.Lpr24
