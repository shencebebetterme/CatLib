/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:11:08 +08:00
-/
import CatLib.RepresentationTheory.Projective.MinimalCohomology
import CatLib.RepresentationTheory.Projective.ExceptionalRadical

open CatLib CatLib.ProjectiveRep CatLib.ProjectiveRep.Clifford
open CatLib.IsCentralType.MinimalCounterexample

-- The statement of the first obstruction requires no simple group input.
example {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    (m : IsCentralType.MinimalCounterexample k G)
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] (ne : A ≠ ⊥)
    (minimal : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K)
    {p : ℕ} [Fact p.Prime] (pa : IsPGroup p A) :
    solvableRadical G = Subgroup.centralizer (A : Set G) :=
  m.radical_eq_centralizer A ne minimal pa

#print axioms exists_regular
#print axioms support_formula
#print axioms cut_eq_of_value
#print axioms scalar_at
#print axioms nonzero_value
#print axioms scalar_of_grade
#print axioms commute_at
#print axioms core_le_centralizer
#print axioms symmetric_on_inertia
#print axioms scalar_character
#print axioms scalar_finrank
#print axioms solvable_inertia_quotient
#print axioms scalar_inertia
#print axioms radical_eq_centralizer
#print axioms abelian_radical
#print axioms exists_nonprincipal_character
#print axioms IsCentralType.MinimalCounterexample.nontrivial_character_H1
#print axioms nonabelian_normal_pgroup
#print axioms component_primes
#print axioms exceptional_component_or_pgroup
