/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Full

/-! # Grothendieck rings of complex fusion categories of rank four

Jingcheng Dong, Sébastien Palcoux and Arnaud Plessis,
[Hexagon 2611.00645v2](https://hexagonmath.org/2611.00645v2).

[Basic](Impl/Basic.lean) checks sphericality, the dimension dichotomy and
pseudo-unitary realization independently of the Table 1 search.
[Full](Impl/Full.lean) includes the classification into fifteen based rings
and the sharp bounds. See the
[proof guide](../../docs/papers/GrothendieckRings.md#proof-coverage).
-/

#check CatLib.RankFour.spherical_of_rank_four
#check Papers.Rank4.rank_four_dimension_dichotomy
#check Papers.Rank4.sphericality_and_galois_dichotomy
#check Papers.Rank4.pseudoUnitary_realization_of_rank_four

#check CatLib.RankFour.classification_of_rank_four
#check CatLib.RankFour.grothendieck_ring_iso_table_one
#check CatLib.RankFour.unique_table_one_row
#check CatLib.RankFour.rank_four_sharp_bounds
