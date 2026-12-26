/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Hopf.Representation.
-/
module
/-
Representations of bialgebras and Hopf algebras: homomorphisms, tensor product, dual.
-/
public import CatLib.HopfAlgebra.Representation

@[expose] public section
/-! # Operations on representations of a Hopf algebra -/

open HopfAlgebra
open scoped TensorProduct

namespace Hopf

section Bialgebra

variable (R A : Type*) [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- The trivial representation of a bialgebra `A` over `R`: `a` acts on `R` as multiplication
by the counit `ε a`. It is the unit for the tensor product of representations. -/
def trivialRep : A →ₐ[R] Module.End R R :=
  (Algebra.lmul R R).comp (Bialgebra.counitAlgHom R A)

end Bialgebra

section Tensor

variable {R A V W : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- The *tensor product* of two representations of a bialgebra: `a` acts on `V ⊗ W` through the
coproduct, as `(ρ ⊗ σ) (Δ a) = ∑ ρ a₁ ⊗ σ a₂`.

See more: egno-tensor-categories p.109 -/
noncomputable def tensorRep (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    A →ₐ[R] Module.End R (V ⊗[R] W) :=
  (Module.endTensorEndAlgHom (R := R) (S := R) (A := R) (M := V) (N := W)).comp
    ((Algebra.TensorProduct.map ρ σ).comp (Bialgebra.comulAlgHom R A))

end Tensor

end Hopf
