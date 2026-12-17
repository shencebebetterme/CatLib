/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:38:30 +08:00
-/
module

public import CatLib.HopfAlgebra.Heisenberg.Algebra

/-! # Smash product multiplication on the Heisenberg double (EGNO 7.8.32, 7.10.7(ii))

Every displayed coproduct sum is parameterized by an arbitrary
`Coalgebra.Repr`. In particular no basis or choice of expansion enters
the multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.HeisenbergDouble

open Coalgebra WithConv
open scoped TensorProduct RingTheory.LinearMap

variable (k H : Type*) [Field k] [Ring H] {ι : Type*}

/-- Right translation makes the convolution algebra an `H`-module algebra. -/
theorem translate_mul [Bialgebra k H] (h : H) (φ ψ : Module.Dual k H) (r : Coalgebra.Repr k h ι) :
    toConv ((toConv φ * toConv ψ).ofConv.comp (LinearMap.mulRight k h)) =
      ∑ i ∈ r.index, toConv (φ.comp (LinearMap.mulRight k (r.left i))) *
        toConv (ψ.comp (LinearMap.mulRight k (r.right i))) := by
  apply WithConv.ext
  ext x
  let s := ℛ k x
  change (toConv φ * toConv ψ) (x * h) = _
  rw [(s.mul r).convMul_apply, WithConv.ofConv_sum, LinearMap.sum_apply]
  simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
    Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (s.convMul_apply (toConv (φ.comp (LinearMap.mulRight k (r.left i))))
    (toConv (ψ.comp (LinearMap.mulRight k (r.right i))))).symm

variable [HopfAlgebra k H] [FiniteDimensional k H]

/-- Sweedler formula `((φ # h) ψ)(x) = ∑ φ(x₁) ψ(x₂ h)`. -/
theorem endEquiv_tmul_apply (φ : Module.Dual k H) (h : H) (ψ : Module.Dual k H)
    (x : H) (r : Coalgebra.Repr k x ι) :
    endEquiv k H (tmul φ h) ψ x = ∑ i ∈ r.index, φ (r.left i) * ψ (r.right i * h) := by
  rw [endEquiv_tmul]
  exact r.convMul_apply _ _

/-- EGNO 7.8.32 specialized to the Heisenberg double. In Sweedler notation
`(φ # h)(ψ # t) = ∑ φ(h₁ · ψ) # h₂ t`, where multiplication on the dual
is convolution and `h₁ · ψ` is right translation. -/
theorem tmul_mul_tmul_of_comul (φ : Module.Dual k H) (h : H) (ψ : Module.Dual k H) (t : H)
    (r : Coalgebra.Repr k h ι) :
    tmul φ h * tmul ψ t =
      ∑ i ∈ r.index, tmul (toConv φ * toConv (ψ.comp (LinearMap.mulRight k (r.left i)))).ofConv
        (r.right i * t) := by
  apply (endEquiv k H).injective
  rw [map_mul, map_sum]
  apply LinearMap.ext
  intro χ
  rw [Module.End.mul_apply, endEquiv_tmul, endEquiv_tmul, translate_mul k H h ψ _ r,
    Finset.mul_sum, WithConv.ofConv_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [endEquiv_tmul, WithConv.toConv_ofConv, mul_assoc]
  have e : (χ.comp (LinearMap.mulRight k t)).comp (LinearMap.mulRight k (r.right i)) =
      χ.comp (LinearMap.mulRight k (r.right i * t)) := by
    ext a
    exact congrArg χ (mul_assoc _ _ _)
  rw [e]

end CatLib.HeisenbergDouble
