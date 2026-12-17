/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Basic
-- Uncomment the next import to run the expensive census and load the full classification.
-- public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Full

/-! # Grothendieck rings of complex fusion categories of rank four

Jingcheng Dong, Sébastien Palcoux and Arnaud Plessis,
[Hexagon 2611.00645v2](https://hexagonmath.org/2611.00645v2).

[Basic](Impl/Basic.lean) checks the arguments and models independent of the census.
[Full](Impl/Full.lean) includes the classification into the fifteen rings of Table 1,
the dimension dichotomy and the sharp bounds. See the
[proof guide](../../docs/papers/GrothendieckRings.md#proof-coverage) for the scope
of the direct v2 argument.
-/

-- With the full import enabled, uncomment these checks for the main results.
-- open CatLib CatLib.RankFour Papers.Rank4
-- #check spherical_of_rank_four
-- #check rank_four_dimension_dichotomy
-- #check classification_of_rank_four
-- #check grothendieck_ring_iso_table_one
-- #check unique_table_one_row
-- #check rank_four_sharp_bounds
