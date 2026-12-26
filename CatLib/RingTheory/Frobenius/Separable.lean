/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Separable and fully dualizable algebras over a commutative ring.
-/
public import CatLib.RingTheory.Frobenius.Triple
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section
/-! # Separable algebras and fully dualizable algebras -/

open scoped TensorProduct

namespace Frobenius

variable (k A : Type*) [CommRing k] [Ring A] [Algebra k A]

/-- A `k`-algebra `A` is separable when some `A`-central element `∑ xᵢ ⊗ yᵢ` of `A ⊗[k] A`
is sent to `1` by the multiplication map, `∑ xᵢ * yᵢ = 1`.

See more: schommer-pries-thesis-2d-extended-tqft p.263 -/
def IsSeparableAlgebra : Prop :=
  ∃ e : A ⊗[k] A, IsCentralElement e ∧ LinearMap.mul' k A e = 1

end Frobenius
