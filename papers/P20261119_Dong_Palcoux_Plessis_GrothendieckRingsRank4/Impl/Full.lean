/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Basic
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.ModelDimensionBridge
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.ModelDimensionOrbits
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.UniformBounds
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.TableOne
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.CyclotomicClassification

/-! # Grothendieck rings of complex fusion categories of rank four — full classification

Jingcheng Dong, Sébastien Palcoux and Arnaud Plessis, version 2 of
[Grothendieck rings of fusion categories of rank four](https://hexagonmath.org/pdf/2611.00645v2).

Theorem 3.1 has two conclusions. Every rank-four category admits a spherical
structure. It has a pseudo-unitary Galois conjugate unless
it has global dimension five and the based ring of the Fibonacci product.
The unconditional Lean proof constructs the center action at its ribbon
twist level. Corollary 3.2 constructs an actual pseudo-unitary model in both
cases. These results are also available in the default reader.

The kernel checks the bounded search and the d-number obstructions
used in the Table 1 classification. The earlier supplementary census
is independent of the results in this reader.
-/

open CatLib CatLib.RankFour Papers.Rank4

-- §3.1–2. Signed lifts, spherical descent, and the cubic Galois pairing.
#check cubic_conjugate_dimension

-- §3.5. Exact weighted moments and the discriminant sieve for the quartic ratio.
#check QuarticProfiles.census_counts
#check QuarticProfiles.census_six
#check QuarticProfiles.six_traces
#check quartic_conductor_obstruction
#check quartic_dirichlet_obstruction
#check quartic_estimate_of_cyclotomic_congruence
#check spherical_of_quartic_signed_conductors

-- Theorem 3.1 and Corollary 3.2.
#check QuadraticConductor.spherical_of_quadratic_conductors
#check CatLib.RankFour.galois_dichotomy_of_rank_four
#check CatLib.RankFour.spherical_of_rank_four
#check rank_four_dimension_dichotomy
#check rank_four_galois_dichotomy
#check sphericality_and_galois_dichotomy
#check sphericality_and_galois_dichotomy_of_center_cyclotomic
#check pseudoUnitary_realization_of_rank_four
#check categorifiable_rank_four_has_pseudoUnitary_realization

-- §§5–6 and Table 1. The uniform bounds feed the census. The based
-- equivalence takes the distinguished integral basis to the simple classes.
#check CatLib.RankFour.rank_four_uniform_bounds
#check CatLib.RankFour.classification_of_nonselfdual
#check CatLib.RankFour.classification_of_selfDual_invertible
#check CatLib.RankFour.classification_of_rank_four
#check CatLib.RankFour.grothendieck_ring_iso_table_one
#check grothendieck_ring_iso_table_one_of_center_cyclotomic
#check CatLib.RankFour.unique_table_one_row
#check CatLib.RankFour.rank_four_sharp_bounds
