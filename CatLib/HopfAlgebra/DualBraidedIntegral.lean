/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Invariant two-sided integrals of the braided Hopf algebra dual to a quasitriangular Hopf algebra.
-/
public import CatLib.HopfAlgebra.LMinus
public import CatLib.HopfAlgebra.AdjointCoinvariants

@[expose] public section
/-! # Invariant forms and the braided comultiplication -/

open TensorProduct HopfAlgebra

namespace Hopf

variable {k : Type*} {A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- A linear form `σ` is invariant under the adjoint action exactly when
`σ (x y) = σ (y S² x)`. -/
theorem isAdInvariant_iff_apply_mul_comm (σ : A →ₗ[k] k) :
    IsAdInvariant k σ ↔ ∀ x y : A, σ (x * y) = σ (y * antipode k (antipode k x)) := by
  simpa [IsAdInvariant] using map_adjoint_eq_counit_smul_iff σ

/-- The flip of `∇x` in terms of `R` and `Δ x`. -/
theorem comm_dualBraidedComul (R : A ⊗[k] A) (x : A) :
    TensorProduct.comm k A A (dualBraidedComul R x) =
      TensorProduct.map (LinearMap.mul' k A) (TensorProduct.lift (adjoint k))
        (TensorProduct.tensorTensorTensorComm k A A A A (R ⊗ₜ[k] Coalgebra.comul x)) := by
  simp [dualBraidedComul]

/-- For an invariant `σ`, `(σ ⊗ id) ∇x = (id ⊗ σ) (Δ x)`. -/
theorem IsUniversalRMatrix.lid_rTensor_dualBraidedComul {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {σ : A →ₗ[k] k} (hσ : IsAdInvariant k σ) (x : A) :
    TensorProduct.lid k A (σ.rTensor A (dualBraidedComul R x)) =
      TensorProduct.rid k A (σ.lTensor A (Coalgebra.comul (R := k) x)) := by
  have hflip : ∀ Z : A ⊗[k] A, TensorProduct.lid k A (σ.rTensor A Z) =
      TensorProduct.rid k A (σ.lTensor A (TensorProduct.comm k A A Z)) := by
    intro Z
    induction Z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have key : ∀ P X : A ⊗[k] A,
      TensorProduct.rid k A (σ.lTensor A (TensorProduct.map (LinearMap.mul' k A)
        (TensorProduct.lift (adjoint k))
        (TensorProduct.tensorTensorTensorComm k A A A A (P ⊗ₜ[k] X)))) =
      TensorProduct.rid k A ((Coalgebra.counit (R := k)).lTensor A P) *
        TensorProduct.rid k A (σ.lTensor A X) := by
    intro P X
    induction P using TensorProduct.inductionOn with
    | tmul a b =>
      induction X using TensorProduct.inductionOn with
      | tmul l r =>
        simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply, TensorProduct.lift.tmul, LinearMap.lTensor_tmul,
          TensorProduct.rid_tmul, hσ b r, smul_mul_smul_comm]
      | add x y hx hy => simp only [tmul_add, map_add, mul_add, hx, hy]
    | add P₁ P₂ h₁ h₂ => simp only [add_tmul, map_add, add_mul, h₁, h₂]
  rw [hflip, comm_dualBraidedComul, key, hR.rid_counit_lTensor, one_mul]

end Hopf
