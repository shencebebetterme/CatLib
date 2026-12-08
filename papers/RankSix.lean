module

public import CatLib.Models.RankSix.CategoricalBounds
public import CatLib.Models.RankSix.Pointed
public import CatLib.Models.RankSix.Subrings

/-! # Grothendieck rings of complex fusion categories of rank six

Sébastien Palcoux, <https://hexagonmath.org/2611.01078v2>.
The quantified model type below consists of the 61 published tables. The
unrestricted sphericality, exhaustion and reconstruction steps remain open in Lean.
-/

open CatLib.RankSix

-- Theorem 1.1 and its registry. Multiplication in each row satisfies the
-- based-ring identities. Two pointed categories realize their rows.
#check table
#check model_count
#check table_laws
#check eq_of_isomorphic
#check cyclic_realization
#check symmetric_realization

-- Corollary 1.2, restricted to the registry and its categorifications.
#check sharp_multiplicity
#check extremal_character
#check sharp_global_dimension
#check global_bound_of_categorification

-- Corollary 11.3 and Theorem 11.4. Duality and embeddings of the five
-- rank-three model tables are tested in the supplied basis.
#check self_dual_distribution
#check rank_three_subring_count
#check rank_three_subring_types
#check rank_three_incidence

-- Theorem 11.6, last column. A single generator or a family of generators
-- acts without multiplicities on every simple.
#check multiplicity_free_generators
