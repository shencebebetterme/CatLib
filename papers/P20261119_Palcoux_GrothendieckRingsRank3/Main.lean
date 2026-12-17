/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.Models.Ising.UnitaryModular

public import CatLib.Classification.RankThree.MainTheorem
public import CatLib.Classification.RankThree.Consequences

/-! # Grothendieck rings of complex fusion categories of rank three

Reading guide to [Palcoux, rank 3](https://hexagonmath.org/pdf/2611.00642v1).
The basis labels `0, 1, 2` denote `1, X, Y`. In the self-dual case,
`selfDualTable k l m n` records the coefficients of the paper's `K(k,l,m,n)`.

[Proof coverage for ranks two through four](../../docs/papers/GrothendieckRings.md#proof-coverage)
-/

open CatLib.RankThree

-- §1. Theorem 1.1 and the five rows of Table 1, in their printed order.
#check theorem_1_1
#check Model
#check table
#check unitaryRealization
#check UnitaryCategory
#check unitaryEquivalence
#check CatLib.Ising.hilbertEquivalence
#check CatLib.Ising.hilbert_sMatrix

-- §2. Equations (2.1)–(2.2) and the Casimir polynomial of the self-dual rule.
#check category_normal_form
#check selfDualTable_laws
#check Parameters.casimir_charpoly
-- Lemma 2.1, the cyclic, totally real field of signed dimensions in the cubic case.
#check liftDimensionField_cyclic
#check liftDimensionField_totallyReal

-- §3. Central induction gives twist moments and forces mass at twist one.
-- Lemma 3.1 identifies twelve constituents at squared twist one.
#check center_moment_zero_one
#check inducedUnit_forced_mass
#check cubic_twelve_constituents

-- §4. Proposition 4.1, the cubic bound. Remark 4.2 gives its sharp moment example.
#check cubic_parameters_of_induction_cyclotomic
#check cubic_bound_of_moments
#check six_moment_atom_bound_attained
#check order_fourteen_contains_cubic
-- Proposition 4.3 identifies the cubic parameters and supplies a spherical structure.
#check cubic_category_parameters
#check cubic_categorification_spherical
-- Theorem 4.4, spherical descent in all three cases.
#check category_admits_spherical

-- §5. Proposition 5.1, the two-moment bound, and the completion of Theorem 1.1.
#check category_twoMomentBound
#check near_group_multiplicity_le_two
#check category_classification
#check grothendieck_ring_classification
#check card_tensorInvertible_simples
