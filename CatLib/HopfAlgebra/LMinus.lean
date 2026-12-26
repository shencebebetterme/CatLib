/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The operators `l_V⁻(v ⊗ w)` on the finite-dimensional modules of a quasitriangular Hopf
algebra, and the braided Hopf subalgebra `u` that the corresponding elements span.
-/
public import CatLib.HopfAlgebra.FDRep
public import CatLib.HopfAlgebra.Drinfeld

@[expose] public section
/-! # The operators `l_V⁻(v ⊗ w)` and the braided Hopf subalgebra `u` -/

namespace Hopf

universe u v

open TensorProduct HopfAlgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- The linear map `∇` attached to a Hopf algebra `A` and a two-tensor `R = ∑ R'ᵢ ⊗ R''ᵢ`: for
`Δ x = ∑ x₁ ⊗ x₂` it sends `x` to `∑ (R''ᵢ ▷ x₂) ⊗ R'ᵢ x₁`, where `a ▷ y = ∑ a₁ y S(a₂)` is the
adjoint action. For a universal R-matrix `R` it is the comultiplication of the braided Hopf
algebra `U`. -/
noncomputable def dualBraidedComul (R : A ⊗[k] A) : A →ₗ[k] A ⊗[k] A :=
  (TensorProduct.comm k A A).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.mul' k A) (TensorProduct.lift (adjoint k)) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k A A A A).toLinearMap ∘ₗ
    TensorProduct.mk k (A ⊗[k] A) (A ⊗[k] A) R ∘ₗ Coalgebra.comul

end Hopf
