/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.MonoidalStrictification
public import Mathlib.CategoryTheory.Monoidal.Free.Coherence
public import CatLib.CategoryTheory.Monoidal.StringDiagram.IterateCoherence
public import CatLib.CategoryTheory.Monoidal.StringDiagram.RoutingIso

/-! # Natural associativity and commutativity

Saunders Mac Lane (1963). [Source](https://www.mscs.dal.ca/~selinger/papers/papers/graphical-bib/public/MacLane-natural-associativity-and-commutativity-1963.pdf#page=6)

Characterize coherence of iterated tensor functors by the pentagon,
symmetry, hexagon and unit diagrams in the three settings of §§3–5.
Realize each permutation and detect universal equality on tuples of values.

[Paper 39 · scope and proofs](../../docs/papers/Foundations.md#p39)
-/

open CategoryTheory CatLib

-- Coherence for monoidal words and the equivalence obtained by evaluating words.
#check FreeMonoidalCategory.subsingleton_hom
#check Strictification.strictMonoidalEquivalence
#check Strictification.strictMonoidalEquivalence_isMonoidal

open TensorReassociation StringDiagram

-- Theorems 3.1, 4.2 and 5.1. All three criteria for iterated tensor functors.
#check MacLane.Iterates
#check MacLane.associative_iterates_iff
#check MacLane.commutative_iterates_iff
#check MacLane.unital_iterates_iff

-- The equivalent pointwise criteria, and sufficiency with one unit equation.
#check MacLane.CoherentAt
#check MacLane.associative_iff
#check MacLane.commutative_iff
#check MacLane.unital_iff
#check MacLane.unital_coherence
#check Commutor.unitEquations
#check Commutor.symmetric

-- Adjoin a unit and reflect equality of paths.
#check FormalUnit.fullyFaithful
#check FormalUnit.monoidal
#check FormalUnit.inclusionComparison
#check Commutor.extend_hexagon
#check MacLane.reflect
#check MacLane.symmetric_reflect

-- Split the variables. Distinguish occurrences of repeated letters.
#check StructuralPath.subst_natural
#check StructuralPath.separate_natural
#check StructuralPath.equal_of_factors
#check StructuralPath.coherence
#check StructuralPath.letter_route
#check StructuralPath.coherence_of_route
#check StructuralPath.nonempty_iff
#check StructuralPath.exists_route

-- Natural transformations, including detection of the universal equations in types.
#check StructuralPath.iso_naturality
#check StructuralPath.naturalIso_eq
#check StructuralPath.naturalIso_eq_of_route
#check StructuralPath.read_iso
#check StructuralPath.tuple_eq_iff
#check StructuralPath.types_iff
#check StructuralPath.naturalIso_eq_of_types

-- The permutation action of §6, with the qualification on faithfulness.
#check Routing.unique
#check Routing.iso_trans
#check Routing.iso_pair
#check Routing.iso_swap
#check Routing.injective_types
#check Routing.action
#check Routing.unit_not_injective
