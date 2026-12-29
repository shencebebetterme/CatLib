/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:32:12 +08:00
-/
module

import CatLib.Classification.RankFive.PerfectQuintic
import CatLib.FusionCategory.Grothendieck.CategoryRelabeling

/-! # Regression tests for quintic degree in rank five -/

open CatLib CatLib.RankFive CatLib.IntrinsicSphericalization CategoryTheory FusionTable

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (rank : Fintype.card (SimpleClass C) = 5)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (deg : Module.finrank ℚ (dimensionField C) = 5)

include rank irr deg

example (i j : SimpleClass C) (ne : i ≠ j) : fusionFPDim ℂ i.rep ≠ fusionFPDim ℂ j.rep :=
  (PerfectQuintic.dimensions_distinct rank irr deg).ne ne

example (p : PivotalStructure C) :
    ∑ i : SimpleClass C, secondIndicator p i.rep * (fusionFPDim ℂ i.rep : ℂ) ≠ 1 :=
  PerfectQuintic.indicator_not_unit rank irr deg p

omit irr in
example (pu : IsPseudoUnitary C) (perfect : Subsingleton (Skeleton C)ˣ) :
    ∃ e : Fin 5 ≃ SimpleClass C, categoryTable ℂ e = table .adjointSU2Level9 :=
  (perfect_quintic rank pu perfect deg).exists_categoryTable
