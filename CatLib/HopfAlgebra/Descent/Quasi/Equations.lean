/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:42:11 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Quasi.Extension
public import CatLib.HopfAlgebra.QuasiRep.Maschke

/-! # Quasi-Hopf equations over a coefficient ring

The associator, antipode and their inverses are all retained in
the model. Keeping a normalized integral allows semisimplicity to
be checked after specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.Quasi
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
local notation "T₂" => A ⊗[R] A
local notation "T₃" => A ⊗[R] (A ⊗[R] A)
local notation "T₄" => A ⊗[R] (A ⊗[R] (A ⊗[R] A))

structure Data (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  delta : A →ₗ[R] A ⊗[R] A
  counit : A →ₗ[R] R
  phi : A ⊗[R] (A ⊗[R] A)
  invPhi : A ⊗[R] (A ⊗[R] A)
  antipode : A →ₗ[R] A
  inverse : A →ₗ[R] A
  alpha : A
  beta : A
  integral : A

def contract (f g : A →ₗ[R] A) : T₂ →ₗ[R] A :=
  (LinearMap.mul' R A).comp (TensorProduct.map f g)

def triple (f g h : A →ₗ[R] A) : T₃ →ₗ[R] A :=
  (LinearMap.mul' R A).comp (TensorProduct.map f (contract g h))

namespace Data

variable (d : Data R A)

def onLeft : T₂ →ₗ[R] T₃ :=
  (TensorProduct.assoc R A A A).toLinearMap.comp (d.delta.rTensor A)

def onFirst : T₃ →ₗ[R] T₄ :=
  (TensorProduct.assoc R A A T₂).toLinearMap.comp (d.delta.rTensor T₂)

def append (t : T₃) : T₄ :=
  ((TensorProduct.assoc R A A A).toLinearMap.lTensor A)
    (TensorProduct.assoc R A T₂ A (t ⊗ₜ[R] (1 : A)))

def counitLeft : T₂ →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap.comp (d.counit.rTensor A)

def counitRight : T₂ →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap.comp (d.counit.lTensor A)

structure Laws : Prop where
  delta_one : d.delta 1 = 1
  delta_mul : ∀ x y, d.delta (x*y) = d.delta x * d.delta y
  counit_one : d.counit 1 = 1
  counit_mul : ∀ x y, d.counit (x*y) = d.counit x * d.counit y
  phi_inv : d.phi * d.invPhi = 1
  inv_phi : d.invPhi * d.phi = 1
  quasi_coassoc : ∀ x, d.delta.lTensor A (d.delta x) =
    d.phi * d.onLeft (d.delta x) * d.invPhi
  pentagon : ((d.delta.lTensor A).lTensor A) d.phi * d.onFirst d.phi =
    ((1 : A) ⊗ₜ[R] d.phi) * (d.onLeft.lTensor A) d.phi * append d.phi
  counit_left : ∀ x, d.counitLeft (d.delta x) = x
  counit_right : ∀ x, d.counitRight (d.delta x) = x
  normalized : d.counitLeft.lTensor A d.phi = 1
  antipode_one : d.antipode 1 = 1
  antipode_mul : ∀ x y, d.antipode (x*y) = d.antipode y * d.antipode x
  inverse_left : ∀ x, d.inverse (d.antipode x) = x
  inverse_right : ∀ x, d.antipode (d.inverse x) = x
  eval_identity : ∀ x, contract d.antipode (LinearMap.mulLeft R d.alpha) (d.delta x) =
    d.counit x • d.alpha
  coeval_identity : ∀ x, contract (LinearMap.mulRight R d.beta) d.antipode (d.delta x) =
    d.counit x • d.beta
  triangle : triple (LinearMap.mulRight R d.beta) d.antipode (LinearMap.mulLeft R d.alpha)
    d.phi = 1
  triangle_inv : triple ((LinearMap.mulRight R d.alpha).comp d.antipode)
    (LinearMap.mulRight R d.beta) d.antipode d.invPhi = 1
  invariant : ∀ x, x * d.integral = d.counit x • d.integral
  normalized_integral : d.counit d.integral = 1

end Data

end CatLib.ScalarDescent.Quasi
