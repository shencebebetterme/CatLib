/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:59:45 +08:00
-/
import CatLib.TwoCategory.Pointed.LinearAlgebra

/-! # Client checks for the 2Vect algebra at a transgressed flux -/

namespace CatLib.TwoCategory.Pointed.FluxAlgebra
open CategoryTheory TwoVect

variable {G : Type} [Group G] {π : G → G → G → G → ℂˣ}
  (h : IsFourCocycle π) (g : G) [Fintype (Stab g)]

example : Simple (algebra h g).algebra.unit := connected h g

example : Nonempty ((algebra h g).algebra.mul ≅ (algebra h g).opposite.algebra.mul) :=
  ⟨(braiding h g).val⟩

example : Nonempty (RigidCategory (algebra h g).toMonoidal.base.carrier) :=
  ⟨rigid h g⟩

#print axioms algebra
#print axioms connected
#print axioms braiding
#print axioms rigid
#print axioms multiplication
#print axioms identification
#print axioms separable
#print axioms modular
#print axioms nondegenerate
#print axioms loopsVec
#print axioms biequivalence_iff

end CatLib.TwoCategory.Pointed.FluxAlgebra
