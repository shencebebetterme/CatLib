/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:15:44 +08:00
-/
module

import CatLib.Classification.RankFive.PerfectQuartic

/-! # Quartic exclusion in rank five -/

open CatLib CatLib.RankFive CatLib.IntrinsicSphericalization CategoryTheory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (rank : Fintype.card (SimpleClass C) = 5) (pu : IsPseudoUnitary C)
include rank pu

example (deg : Module.finrank ℚ (dimensionField C) = 4) :
    Nontrivial (Skeleton C)ˣ := by
  apply not_subsingleton_iff_nontrivial.mp
  intro perfect
  exact perfect_quartic_impossible rank pu perfect deg

example (perfect : Subsingleton (Skeleton C)ˣ)
    [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)] :
    Fintype.card (dimensionField C ≃ₐ[ℚ] dimensionField C) ≠ 4 := by
  rw [dimensionField_card C]
  exact perfect_quartic_impossible rank pu perfect
