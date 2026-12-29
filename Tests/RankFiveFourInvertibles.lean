/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:49:05 +08:00
-/
module

import CatLib.Classification.RankFive.FourInvertibles

/-! # The nonintegral four-unit branch in arbitrary universes -/

noncomputable section
open CatLib RankFive CategoryTheory FusionTable

example {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (rank : Fintype.card (SimpleClass C) = 5) (four : Nat.card (Skeleton C)ˣ = 4)
    (ni : ¬ IsIntegralFusion (C:=C) ℂ) :
    Relabels (categoryRule ℂ C) (RankFive.table .nearGroupC4) ∨
    Relabels (categoryRule ℂ C) (RankFive.table .nearGroupKlein) :=
  near_group_four_cases rank four ni

#print axioms CatLib.RankFive.near_group_four_cases
#print axioms CatLib.RankFive.near_group_four
