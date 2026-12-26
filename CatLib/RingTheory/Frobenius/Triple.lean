/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Frobenius algebras in the form of triples `(A, ε, e)`.
-/
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section
/-! # Frobenius algebras as triples -/

open scoped TensorProduct

namespace Frobenius

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- An element `e = ∑ xᵢ ⊗ yᵢ` of `A ⊗[k] A` is `A`-central when
`∑ (w * xᵢ) ⊗ yᵢ = ∑ xᵢ ⊗ (yᵢ * w)` for every `w : A`; in the tensor product algebra this
reads `(w ⊗ 1) * e = e * (1 ⊗ w)`.

See more: schommer-pries-thesis-2d-extended-tqft p.260 -/
def IsCentralElement (e : A ⊗[k] A) : Prop :=
  ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)

end Frobenius
