/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:03:01 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GraphIndex
public import CatLib.Models.Haagerup.Realization
public import CatLib.Models.IzumiXu.Realization

/-! # The five small Frobenius–Perron dimensions and their realizations -/

public section
namespace CatLib.FusionCategory
open CategoryTheory Real

theorem small_realizations {d : ℝ} (lo : 2 < d) (hi : d ≤ 76/33) :
    Realizes d ↔
      d = (√7 + √3)/2 ∨ d = √5 ∨ d = 1 + 2*cos (2*π/7) ∨
      d = (1 + √5)/√2 ∨ d = (1 + √13)/2 := by
  constructor
  · rintro ⟨C,cat,fus,i,rfl⟩
    exact fp_classification ℂ i.rep lo hi
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · exact IzumiXu.Diagonal.realized
    · simpa using root_realized 5
    · exact seven_realized
    · exact twenty_realized
    · exact Haagerup.realized

end CatLib.FusionCategory
