/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.Algebra.Module.Equiv.Opposite

/-! # Quasi-bialgebras and quasi-antipodes (EGNO §§5.12–5.13)

All tensor powers in the pentagon are associated to the right. The coproduct
and counit are algebra homomorphisms on the given algebra.
-/

@[expose] public section

noncomputable section

open TensorProduct
namespace CatLib

variable {k H : Type*} [Field k] [Ring H] [Algebra k H]
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "T₄" => H ⊗[k] (H ⊗[k] (H ⊗[k] H))

namespace QuasiBialgebra

/-- Apply the coproduct to the first factor of a three-tensor and reassociate to the right. -/
def deltaFirst (δ : H →ₗ[k] T₂) (t : T₃) : T₄ :=
  TensorProduct.assoc k H H T₂ (δ.rTensor T₂ t)

/-- Apply the coproduct to the middle factor of a three-tensor. -/
def deltaMiddle (δ : H →ₗ[k] T₂) (t : T₃) : T₄ :=
  (((TensorProduct.assoc k H H H).toLinearMap.comp (δ.rTensor H)).lTensor H) t

/-- Append the identity to a three-tensor and reassociate the result to the right. -/
def appendOne (t : T₃) : T₄ :=
  ((TensorProduct.assoc k H H H).toLinearMap.lTensor H)
    (TensorProduct.assoc k H T₂ H (t ⊗ₜ[k] (1 : H)))

end QuasiBialgebra

/-- Definition 5.12.5. The coproduct on the algebra `H` is coassociative up to
conjugation by the invertible associator. The four identities are (5.21)–(5.24). -/
structure QuasiBialgebra (k H : Type*) [Field k] [Ring H] [Algebra k H] where
  /-- The unital coproduct, before imposing ordinary or quasi-coassociativity. -/
  delta : H →ₐ[k] H ⊗[k] H
  /-- The counit is an algebra character of `H`. -/
  counit : H →ₐ[k] k
  /-- The associator Φ, represented with right-associated tensor factors. -/
  associator : (H ⊗[k] (H ⊗[k] H))ˣ
  /-- Conjugation by Φ intertwines the two iterated coproducts. -/
  quasi_coassoc : ∀ h, delta.toLinearMap.lTensor H (delta h) =
    associator.val * TensorProduct.assoc k H H H (delta.toLinearMap.rTensor H (delta h)) *
      (associator⁻¹).val
  /-- In four tensor factors the two paths around the pentagon give equal elements. -/
  pentagon : (delta.toLinearMap.lTensor H |>.lTensor H) associator.val *
      QuasiBialgebra.deltaFirst delta.toLinearMap associator.val =
    ((1 : H) ⊗ₜ[k] associator.val) * QuasiBialgebra.deltaMiddle delta.toLinearMap associator.val *
      QuasiBialgebra.appendOne associator.val
  /-- Applying the counit to the first factor recovers the input. -/
  counit_left : ∀ h, TensorProduct.lid k H (counit.toLinearMap.rTensor H (delta h)) = h
  /-- Applying the counit to the second factor recovers the input. -/
  counit_right : ∀ h, TensorProduct.rid k H (counit.toLinearMap.lTensor H (delta h)) = h
  /-- Applying the counit to the middle factor of Φ gives the tensor square's identity. -/
  normalized : (((TensorProduct.lid k H).toLinearMap.comp (counit.toLinearMap.rTensor H)).lTensor H)
    associator.val = 1

namespace QuasiBialgebra

/-- An ordinary Mathlib bialgebra gives a quasi-bialgebra with trivial associator. -/
def ofBialgebra (k H : Type*) [Field k] [Ring H] [Bialgebra k H] : QuasiBialgebra k H where
  delta := Bialgebra.comulAlgHom k H
  counit := Bialgebra.counitAlgHom k H
  associator := 1
  quasi_coassoc h := by simp
  pentagon := by simp [deltaFirst, deltaMiddle, appendOne, Algebra.TensorProduct.one_def]
  counit_left h := by simp [Bialgebra.counitAlgHom, Bialgebra.comulAlgHom]
  counit_right h := by simp [Bialgebra.counitAlgHom, Bialgebra.comulAlgHom]
  normalized := by simp [Algebra.TensorProduct.one_def]

/-- Apply linear maps `f` and `g` to the two factors, then multiply in their given order. -/
def contract (f g : H →ₗ[k] H) : T₂ →ₗ[k] H :=
  (LinearMap.mul' k H).comp (TensorProduct.map f g)

/-- On a pure tensor the contraction multiplies the two images. -/
@[simp] theorem contract_tmul (f g : H →ₗ[k] H) (x y : H) :
    contract f g (x ⊗ₜ[k] y) = f x * g y := by simp [contract]

/-- Forget the reversed multiplication in the target of an algebra antihomomorphism. -/
def unopAntipode (S : H →ₐ[k] Hᵐᵒᵖ) : H →ₗ[k] H :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap.comp S.toLinearMap

/-- The three-tensor contraction sends `x ⊗ y ⊗ z` to `f x * g y * h z`. -/
def contractThree (f g h : H →ₗ[k] H) : T₃ →ₗ[k] H :=
  (LinearMap.mul' k H).comp (TensorProduct.map f (contract g h))

/-- On pure tensors the output order is `f x * (g y * h z)`. -/
@[simp] theorem contractThree_tmul (f g h : H →ₗ[k] H) (x y z : H) :
    contractThree f g h (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = f x * (g y * h z) := by simp [contractThree]

end QuasiBialgebra

open QuasiBialgebra in
/-- Definition 5.13.2. A quasi-antipode consists of an algebra antihomomorphism and
two elements `α`, `β`. The last two equations contract Φ and Φ⁻¹ in opposite orders. -/
structure QuasiAntipode (Q : QuasiBialgebra k H) where
  /-- The antipode as an algebra map into the opposite algebra. -/
  S : H →ₐ[k] Hᵐᵒᵖ
  /-- Evaluation element. -/
  α : H
  /-- Coevaluation element. -/
  β : H
  /-- Σ S(h₁) α h₂ = ε(h) α. -/
  eval_identity : ∀ h, contract (unopAntipode S) (LinearMap.mulLeft k α) (Q.delta h) =
    Q.counit h • α
  /-- Σ h₁ β S(h₂) = ε(h) β. -/
  coeval_identity : ∀ h, contract (LinearMap.mulRight k β) (unopAntipode S) (Q.delta h) =
    Q.counit h • β
  /-- Σ Φ₁ β S(Φ₂) α Φ₃ = 1. -/
  triangle : contractThree (LinearMap.mulRight k β) (unopAntipode S) (LinearMap.mulLeft k α)
    Q.associator.val = 1
  /-- Σ S(Φ̄₁) α Φ̄₂ β S(Φ̄₃) = 1 for Φ̄ = Φ⁻¹. -/
  triangle_inv : contractThree ((LinearMap.mulRight k α).comp (unopAntipode S))
    (LinearMap.mulRight k β) (unopAntipode S) (Q.associator⁻¹).val = 1

/-- EGNO calls `Q` quasi-Hopf when it admits a quasi-antipode with bijective underlying map. -/
def QuasiBialgebra.IsQuasiHopf (Q : QuasiBialgebra k H) : Prop :=
  ∃ s : QuasiAntipode Q, Function.Bijective s.S

end CatLib
