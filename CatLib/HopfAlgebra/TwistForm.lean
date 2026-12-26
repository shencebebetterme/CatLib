/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The clasp form and the full twist forms of a factorizable ribbon Hopf algebra.
-/
public import CatLib.HopfAlgebra.IntegralField
public import CatLib.HopfAlgebra.Ribbon.Laws

@[expose] public section
/-! # Clasp form and full twist forms from an integral -/

open Coalgebra HopfAlgebra TensorProduct

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### The coproduct of a ribbon element and of its inverse -/

/-! ### The integral on the clasp element -/

/-! ### The clasp element is invariant under the adjoint action -/

variable (k) in
/-- The linear map `p ⊗ q ↦ (p ⊗ 1) * Z * (S q ⊗ 1)`, whose value at the coproduct of `w` is the
adjoint action of `w` on the first factor of `Z`. -/
noncomputable def adFst (Z : A ⊗[k] A) : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
  LinearMap.mul' k (A ⊗[k] A) ∘ₗ
    TensorProduct.map
      (LinearMap.mulRight k Z ∘ₗ
        (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap)
      ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap ∘ₗ antipode k)

/-- The value of `Hopf.adFst` on a pure tensor. -/
@[simp]
theorem adFst_tmul (Z : A ⊗[k] A) (p q : A) :
    adFst k Z (p ⊗ₜ[k] q) = (p ⊗ₜ[k] (1 : A)) * Z * (antipode k q ⊗ₜ[k] (1 : A)) := by
  simp [adFst]

/-! ### The clasp form as the inverse of contraction with the clasp element -/

/-- Contracting the second leg of the flip of a two-tensor is contracting its first leg. -/
theorem contractSnd_comm {M : Type*} [AddCommGroup M] [Module k M] (Q : M ⊗[k] M)
    (f : Module.Dual k M) :
    contractSnd k (TensorProduct.comm k M M Q) f = TensorProduct.lid k M (f.rTensor M Q) := by
  induction Q using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-! ### Contracting the last leg of two-tensors and of three-tensors -/

/-! ### The integral contracted with the monodromy -/

/-! ### Factorizable ribbon Hopf algebras of finite dimension -/

end Hopf
