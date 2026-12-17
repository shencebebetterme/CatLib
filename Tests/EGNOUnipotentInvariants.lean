/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:42:38 +08:00
-/
import CatLib.RepresentationTheory.UnipotentInvariants

/-! EGNO 4.12.2. Test elementwise unipotence over an arbitrary field and group. -/

open CatLib.RepresentationTheory

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V)

example [Nontrivial V] (h : ∀ g, IsNilpotent (ρ g - 1)) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v :=
  exists_nonzero_fixed_of_unipotent ρ h

example [ρ.IsIrreducible] (h : ∀ g, IsNilpotent (ρ g - 1)) : ρ.IsTrivial :=
  isTrivial_of_irreducible_of_unipotent ρ h

variable (U : Subgroup G) [U.Normal] [ρ.IsSemisimpleRepresentation]

example (h : ∀ u : U, IsNilpotent (ρ u - 1)) :
    Representation.IsTrivial (ρ.comp U.subtype) :=
  isTrivial_of_semisimple_of_normal_unipotent ρ U h

example (faithful : Function.Injective ρ) (h : ∀ u : U, IsNilpotent (ρ u - 1)) : U = ⊥ :=
  eq_bot_of_faithful_of_normal_unipotent ρ U faithful h

#print axioms asAlgebraHom_surjective_of_irreducible
#print axioms exists_irreducible_subrepresentation
#print axioms isTrivial_of_irreducible_of_unipotent_of_isAlgClosed
#print axioms exists_nonzero_fixed_of_unipotent_of_isAlgClosed
#print axioms exists_nonzero_fixed_of_baseChange
#print axioms exists_nonzero_fixed_of_unipotent
#print axioms isTrivial_of_irreducible_of_unipotent
#print axioms isTrivial_of_semisimple_of_normal_unipotent
#print axioms eq_bot_of_faithful_of_normal_unipotent
