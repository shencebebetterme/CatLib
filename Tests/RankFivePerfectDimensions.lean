/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:47:15 +08:00
-/
module

import CatLib.Classification.RankFive.PerfectDimensions
import CatLib.Classification.RankFive.PerfectRows

/-! # Regression tests for perfect, nonintegral fusion rules of rank five -/

open CatLib CatLib.RankFive CatLib.IntrinsicSphericalization CatLib.CharacterProjector
  CategoryTheory FusionTable

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (rank : Fintype.card (SimpleClass C) = 5)
  (perfect : Subsingleton (Skeleton C)ˣ)
  (deg : 2 ≤ Module.finrank ℚ (dimensionField C))
include rank perfect

include deg in
example (small : fusionGlobalFPDim (C := C) ℂ ≤ 17) :
    Module.finrank ℚ (dimensionField C) = 5 := by
  have bound := dimensionField_degree_le_rank C
  rw [rank] at bound
  exact bound.eq_or_lt.resolve_right fun h => small.not_gt (perfect_large rank perfect ⟨deg,h⟩)

include deg in
example (i : SimpleClass C) (hi : i ≠ fusionUnitClass ℂ)
    (small : fusionFPDim ℂ i.rep ≤ 2) :
    Relabels (categoryRule ℂ C) (table .adjointSU2Level9) :=
  (perfect_small rank perfect deg i hi small).1

example (χ : GrothendieckRing C →+* ℂ) : dualCodegree χ ≠ 2 :=
  no_codegree_two rank perfect χ

include deg in
example (χ ψ : GrothendieckRing C →+* ℂ)
    (h : dualCodegree χ = 4) (g : dualCodegree ψ = 4) : χ = ψ := by
  by_contra n
  exact no_two_four rank perfect χ ψ n
    (integral_row_of_small rank perfect deg χ (n := 4) (by simpa) (by decide))
    (integral_row_of_small rank perfect deg ψ (n := 4) (by simpa) (by decide)) h g
