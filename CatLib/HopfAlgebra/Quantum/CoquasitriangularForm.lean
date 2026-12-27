/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-27 13:28:30 +08:00
-/
module

public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.Bialgebra.Basic

/-! # Coquasitriangular forms

The convolution identities use just the bialgebra structure. This
lets FRT bialgebras and Hopf algebras use the same R-form.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Coalgebra TensorProduct WithConv

variable (k H : Type*) [CommRing k] [Ring H] [Bialgebra k H]
local notation "Forms" => WithConv (H ⊗[k] H →ₗ[k] k)

/-- The universal bilinear form of a coquasitriangular bialgebra. The order in
the right argument is reversed, as in the coproduct identity for a universal R. -/
structure CoquasitriangularForm where
  /-- The convolution-invertible R-form. -/
  R : Formsˣ
  mul_right (l g : H) :
    toConv (R.val.ofConv.comp ((TensorProduct.mk k H H).flip (l * g))) =
      toConv (R.val.ofConv.comp ((TensorProduct.mk k H H).flip g)) *
      toConv (R.val.ofConv.comp ((TensorProduct.mk k H H).flip l))
  mul_left (g h : H) :
    toConv (R.val.ofConv.comp (TensorProduct.mk k H H (g * h))) =
      toConv (R.val.ofConv.comp (TensorProduct.mk k H H g)) *
      toConv (R.val.ofConv.comp (TensorProduct.mk k H H h))
  interchange :
    toConv ((Algebra.linearMap k H).comp R.val.ofConv) * toConv (LinearMap.mul' k H) =
      toConv (TensorProduct.lift (LinearMap.mul k H).flip) *
        toConv ((Algebra.linearMap k H).comp R.val.ofConv)

end CatLib
