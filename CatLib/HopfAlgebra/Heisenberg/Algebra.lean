/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:36:32 +08:00
-/
module

public import CatLib.HopfAlgebra.Heisenberg.Linear
public import Mathlib.Algebra.Algebra.TransferInstance

/-! # The Heisenberg double of a finite-dimensional Hopf algebra

The underlying vector space is `H* ⊗ H`. Transport the ring laws through
the canonical linear action, then identify the unit and multiplication on
pure tensors with EGNO 7.8.32. Thus the algebra in 7.10.7(ii) has exactly
the advertised smash product multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib

open Coalgebra WithConv
open scoped TensorProduct RingTheory.LinearMap

/-- The vector space of the Heisenberg double (EGNO 7.10.9).
The algebra structure below uses the right translation action on the dual. -/
def HeisenbergDouble (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] :=
  Module.Dual k H ⊗[k] H

namespace HeisenbergDouble

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

instance : Ring (HeisenbergDouble k H) := fast_instance% (tensorEndEquiv k H).toEquiv.ring

instance : Algebra k (HeisenbergDouble k H) := fast_instance% (tensorEndEquiv k H).toEquiv.algebra k

/-- EGNO 7.10.7(ii). The action by multiplication and right translation
identifies the Heisenberg double with the full endomorphism algebra. -/
def endEquiv : HeisenbergDouble k H ≃ₐ[k] Module.End k (Module.Dual k H) :=
  (tensorEndEquiv k H).toEquiv.algEquiv k

/-- The Heisenberg double has the usual tensor-product vector space. -/
def linearEquiv : Module.Dual k H ⊗[k] H ≃ₗ[k] HeisenbergDouble k H where
  toFun t := t
  invFun t := t
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' s t := by
    apply (endEquiv k H).injective
    exact ((tensorEndEquiv k H).map_add s t).trans ((endEquiv k H).map_add s t).symm
  map_smul' r s := by
    apply (endEquiv k H).injective
    exact ((tensorEndEquiv k H).map_smul r s).trans ((endEquiv k H).toLinearEquiv.map_smul r s).symm

instance finiteDimensional : Module.Finite k (HeisenbergDouble k H) :=
  Module.Finite.equiv (linearEquiv k H)

variable {k H} in
/-- A pure tensor `φ # h` in the smash product. -/
def tmul (φ : Module.Dual k H) (h : H) : HeisenbergDouble k H :=
  linearEquiv k H (φ ⊗ₜ[k] h)

/-- The Heisenberg action on a pure tensor. -/
theorem endEquiv_tmul (φ : Module.Dual k H) (h : H) (ψ : Module.Dual k H) :
    endEquiv k H (tmul φ h) ψ =
      (toConv φ * toConv (ψ.comp (LinearMap.mulRight k h))).ofConv :=
  tensorEndEquiv_tmul k H φ h ψ

/-- The unit is `ε # 1`. -/
theorem tmul_counit_one : tmul (counit (R := k)) (1 : H) = 1 := by
  apply (endEquiv k H).injective
  rw [map_one]
  ext ψ x
  rw [endEquiv_tmul, show toConv (counit (R := k) (A := H)) = 1 from rfl, one_mul]
  simp

/-- An identity of linear maps out of the double can be tested on pure tensors. -/
@[ext] theorem hom_ext {V : Type*} [AddCommMonoid V] [Module k V]
    {f g : HeisenbergDouble k H →ₗ[k] V} (h : ∀ φ x, f (tmul φ x) = g (tmul φ x)) : f = g := by
  have e : f ∘ₗ (linearEquiv k H).toLinearMap = g ∘ₗ (linearEquiv k H).toLinearMap :=
    TensorProduct.ext' h
  ext z
  obtain ⟨t, rfl⟩ := (linearEquiv k H).surjective z
  exact LinearMap.congr_fun e t

end HeisenbergDouble
end CatLib
