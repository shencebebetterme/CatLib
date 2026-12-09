module

public import CatLib.Classification.RankFive.CategoricalBounds
public import CatLib.Models.RankFive.Pointed

/-! # Grothendieck rings of complex fusion categories of rank five

Sébastien Palcoux, <https://hexagonmath.org/2611.00986v2>.
Theorem A (Galois pseudo-unitarity) and the exhaustion and realization clauses
of Theorem B remain open in Lean. The table computations and the subcategory
obstruction below specify their own ranges.
-/

open CatLib.RankFive

-- Introduction, Theorem B and Table 1. The rows are distinct based rings.
#check Model
#check table_laws
#check eq_of_isomorphic
#check model_count
#check invertible_distribution
#check cyclic_realization

-- Proposition 2.2, two-object complement argument. The Ising and half-E₆
-- fusion tables cannot occur as subrings of any rank-five category.
#check no_nearGroup_subring
#check excludes_ising_and_halfE6
#check category_excludes_ising_and_halfE6

-- Theorem 17.1 on the seventeen listed tables. The positive character
-- computes the extremal dimension. Weighted row bounds separate the other rows.
#check extremal_character
#check sharp_multiplicity
#check sharp_global_dimension
#check global_bound_of_categorification
