/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:01:32 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Table
public import CatLib.Models.RankFour.Catalog

/-! # Irrational near-group rows on the cyclic group of order three -/

@[expose] public section
namespace CatLib.RankFour.Model
open CategoryTheory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (e : Fin 4 ≃ SimpleClass C)

/-- No braiding on the near-group row of multiplicity three. -/
theorem nearGroupC3Three_no_braiding (h : categoryTable ℂ e = nearGroupC3Three.table) :
    IsEmpty (BraidedCategory C) :=
  nearGroupC3Three.table_laws.no_braiding_of_nearIntegral e h 1
    (by decide) (by decide) (by decide) (by decide)

/-- No braiding on the near-group row of multiplicity six. -/
theorem nearGroupC3Six_no_braiding (h : categoryTable ℂ e = nearGroupC3Six.table) :
    IsEmpty (BraidedCategory C) :=
  nearGroupC3Six.table_laws.no_braiding_of_nearIntegral e h 1
    (by decide) (by decide) (by decide) (by decide)

end CatLib.RankFour.Model
