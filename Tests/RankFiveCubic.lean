/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:21:26 +08:00
-/
module

import CatLib.Classification.RankFive.Cubic

/-! # Rank five in the cubic dimension field case -/

open CategoryTheory MonoidalCategory CatLib CatLib.FusionTable CatLib.RankFive
open CatLib.IntrinsicSphericalization CatLib.CharacterProjector

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

example (p : PivotalStructure C) (χ : GrothendieckRing C →+* ℂ)
    (h : dualCodegree χ = 6) (int : isIntegralRow χ) :
    ∃ t : ℤ, ∑ i : SimpleClass C, secondIndicator p i.rep * χ (GrothendieckRing.of i.rep) =
      2 * (t : ℂ) :=
  indicator_even p χ (n := 6) (by simpa using h) int (by decide)

example (rank : Fintype.card (SimpleClass C) = 5) (pu : IsPseudoUnitary C)
    (perfect : Subsingleton (Skeleton C)ˣ) (deg : Module.finrank ℚ (dimensionField C) = 3) :
    Relabels (categoryRule ℂ C) (table .adjointSU3Level4) :=
  perfect_cubic rank pu perfect deg

#print axioms CatLib.indicator_parity
#print axioms CatLib.CyclicCubic.Frame.conductor_seven
#print axioms CatLib.CyclicCubic.Frame.projected
#print axioms CatLib.RankFive.Cubic.Census.exhaust
#print axioms CatLib.RankFive.Cubic.Case.indicator
#print axioms CatLib.RankFive.Cubic.Case.projected
#print axioms CatLib.RankFive.Cubic.Seventh.table_eq
#print axioms CatLib.RankFive.Cubic.Case.reconstruct
#print axioms CatLib.RankFive.perfect_cubic
