/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:34:07 +08:00
-/
import CatLib.RepresentationTheory.Projective.ScalarDescent

open CatLib CatLib.ProjectiveRep Subgroup

example {k E : Type*} [Field k] [Group E] [Finite E]
    {G A B J : Subgroup E} {χ φ : E → kˣ} (i : WeightInertia G A χ J B φ)
    (order : (Nat.card G : k) ≠ 0) (test : ∀ b ∈ B, RegularOver G A χ b → b ∈ A) :
    NoRegularCosets G A χ ↔ NoRegularCosets J B φ := by
  rw [i.noRegularCosets_iff order, and_iff_right test]

#print axioms normalizes_lowerCentralSeries
#print axioms exists_central_chief_section
#print axioms InvariantWeight.conj_mem
#print axioms InvariantWeight.one
#print axioms InvariantWeight.inv
#print axioms InvariantWeight.restrict
#print axioms InvariantWeight.commutator
#print axioms WeightFunction.regular
#print axioms RegularOver.weight_eq
#print axioms RegularOver.exists_weightFunction
#print axioms WeightInertia.induced
#print axioms WeightInertia.orthogonal
#print axioms WeightInertia.projection
#print axioms WeightInertia.recover
#print axioms WeightInertia.noRegularCosets
#print axioms WeightInertia.weightProjection
#print axioms WeightInertia.orbit_cancel
#print axioms WeightInertia.orbit_recover
#print axioms WeightInertia.orbit_project
#print axioms WeightInertia.of_noRegularCosets
#print axioms WeightInertia.noRegularCosets_iff
#print axioms WeightInertia.conjugate_le_inertia
#print axioms WeightInertia.fixed_test
#print axioms WeightInertia.fixed_noRegularCosets
#print axioms WeightInertia.moved_le_inertia
#print axioms WeightInertia.noRegularCosets_of_sup
#print axioms WeightInertia.moved_noRegularCosets
#print axioms CoprimeWeight.ak
#print axioms CoprimeWeight.ap
#print axioms CoprimeWeight.index
#print axioms CoprimeWeight.descend
#print axioms CoprimeWeight.of_inertia_normalizer
#print axioms CoprimeWeight.scalar_descent
#print axioms CoprimeWeight.exists_fully_ramified_failure
