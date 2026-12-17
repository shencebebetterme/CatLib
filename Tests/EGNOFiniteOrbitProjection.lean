/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:56:11 +08:00
-/
import CatLib.RepresentationTheory.FiniteOrbitProjection

open CatLib.RepresentationTheory

-- Neither G nor V needs a finiteness assumption.
example {k G V : Type*} [Field k] [CharZero k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (U : Subrepresentation ρ) (p : Module.End k V)
    (im : ∀ x, p x ∈ U) (fix : ∀ x ∈ U, p x = x)
    (fin : (Set.range (fun g : G ↦ (ρ.linHom ρ) g p)).Finite) :
    ∃ W : Subrepresentation ρ, IsCompl U W :=
  exists_complement_of_finite_orbit ρ U p im fix fin

#print axioms fixed_orbit_sum
#print axioms exists_invariant_projection_of_finite_orbit
#print axioms exists_complement_of_finite_orbit
