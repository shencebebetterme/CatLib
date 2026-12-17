/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:59:23 +08:00
-/
import CatLib.RepresentationTheory.ChevalleyGroup

open CatLib.RepresentationTheory

variable {k G V W : Type*} [Field k] [CharZero k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [ρ.IsIrreducible] [σ.IsIrreducible]

example : (ρ.tprod σ).IsSemisimpleRepresentation := chevalley_group ρ σ

example (U : Subrepresentation (ρ.tprod σ)) :
    ∃ N : Subrepresentation (ρ.tprod σ), IsCompl U N := by
  have := chevalley_group ρ σ
  exact exists_isCompl U

#print axioms FunctionTangent.atOne_mul
#print axioms FunctionTangent.diff_coeff_eq_zero
#print axioms FunctionTangent.action_bilinear
#print axioms FunctionTangent.action_tmul
#print axioms FunctionTangent.action_linHom
#print axioms FunctionTangent.finite_range_of_vanish
#print axioms FunctionTangent.finite_conjugates_of_commute
#print axioms tensorStabilizer.conjugate
#print axioms tensorStabilizer.differential
#print axioms exists_invariant_projection_of_finite_orbit
#print axioms exists_complement_of_finite_orbit
#print axioms chevalley_group
