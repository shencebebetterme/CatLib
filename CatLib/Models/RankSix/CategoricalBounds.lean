/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Grothendieck.CategorificationDimension
public import CatLib.Models.RankSix.Dimension

/-! # Global dimensions of rank-six categorifications -/

@[expose] public section

open CategoryTheory

namespace CatLib

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

theorem RankSix.global_bound_of_categorification (m : RankSix.Model)
    (Q : Categorification (RankSix.table_laws m).basedRingData ℂ C) :
    FusionCategory.globalFPDim ℂ C ≤ 810 + 360 * Real.sqrt 5 ∧
    (FusionCategory.globalFPDim ℂ C = 810 + 360 * Real.sqrt 5 ↔ m = .nearGroupC5) := by
  rw [globalFPDim_of_categorification (RankSix.table_laws m) Q]
  exact RankSix.sharp_global_dimension m

end CatLib
