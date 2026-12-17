/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:05:17 +08:00
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Convolution coordinates on the tensor product with the dual

The algebra used in EGNO 7.14.3 is the ordinary tensor product algebra.
The later multiplication in the quantum double uses the same vector space.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open Coalgebra WithConv Module
open scoped TensorProduct RingTheory.LinearMap

section Evaluation

variable (k H : Type*) [Field k] [AddCommGroup H] [Module k H]

/-- Evaluate a tensor on the argument of its dual factor. -/
def eval (x : H) : H ⊗[k] WithConv (Dual k H) →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap ∘ₗ
    (Module.Dual.eval k H x ∘ₗ (WithConv.linearEquiv k _).toLinearMap).lTensor H

@[simp] theorem eval_tmul (x a : H) (φ : WithConv (Dual k H)) :
    eval k H x (a ⊗ₜ[k] φ) = φ.ofConv x • a := rfl

variable [FiniteDimensional k H]

/-- The usual rank-one description of endomorphisms, with the vector on the left. -/
def convLinearEquiv : H ⊗[k] WithConv (Dual k H) ≃ₗ[k] WithConv (H →ₗ[k] H) :=
  (TensorProduct.comm k H (WithConv (Dual k H))).trans <|
    (TensorProduct.congr (WithConv.linearEquiv k _) (LinearEquiv.refl k H)).trans <|
      (dualTensorHomEquiv k H H).trans (WithConv.linearEquiv k _).symm

theorem convLinearEquiv_apply (z : H ⊗[k] WithConv (Dual k H)) (x : H) :
    (convLinearEquiv k H z).ofConv x = eval k H x z := by
  induction z with
  | tmul a φ => rfl
  | add z w hz hw => simp only [map_add, ofConv_add, LinearMap.add_apply, hz, hw]

/-- Evaluations separate tensors. -/
theorem ext {s t : H ⊗[k] WithConv (Dual k H)} (h : ∀ x : H, eval k H x s = eval k H x t) :
    s = t := by
  apply (convLinearEquiv k H).injective
  exact WithConv.ext (LinearMap.ext fun x => by rw [convLinearEquiv_apply, convLinearEquiv_apply, h])

end Evaluation

section Convolution

variable (k H : Type*) [Field k] [Ring H] [Algebra k H] [Coalgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)

theorem convLinearEquiv_mul (s t : H ⊗[k] D) :
    convLinearEquiv k H (s * t) = convLinearEquiv k H s * convLinearEquiv k H t := by
  induction s with
  | add u v hu hv =>
    have hadd : (u + v) * t = u * t + v * t := map_add (LinearMap.mulRight k t) u v
    rw [hadd, map_add, hu, hv, map_add, add_mul]
  | tmul a φ =>
    induction t with
    | add u v hu hv =>
      have hadd : (a ⊗ₜ[k] φ) * (u + v) = (a ⊗ₜ[k] φ) * u + (a ⊗ₜ[k] φ) * v :=
        map_add (LinearMap.mulLeft k (a ⊗ₜ[k] φ)) u v
      rw [hadd, map_add, hu, hv, map_add, mul_add]
    | tmul b ψ =>
      apply WithConv.ext
      apply LinearMap.ext
      intro x
      rw [Algebra.TensorProduct.tmul_mul_tmul, convLinearEquiv_apply, eval_tmul,
        (ℛ k x).convMul_apply, (ℛ k x).convMul_apply, Finset.sum_smul]
      simp only [convLinearEquiv_apply, eval_tmul, smul_mul_assoc, mul_smul_comm, mul_smul]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- The tensor product algebra is the endomorphism space with convolution,
without any compatibility requirement between the algebra and coalgebra on `H`. -/
def convEquiv : H ⊗[k] D ≃ₐ[k] WithConv (H →ₗ[k] H) :=
  AlgEquiv.ofLinearEquiv (convLinearEquiv k H) (by
    apply WithConv.ext
    apply LinearMap.ext
    intro x
    rw [Algebra.TensorProduct.one_def, convLinearEquiv_apply, eval_tmul,
      LinearMap.convOne_apply, LinearMap.convOne_apply, Algebra.algebraMap_self_apply,
      Algebra.algebraMap_eq_smul_one]) (convLinearEquiv_mul k H)

theorem convEquiv_apply (z : H ⊗[k] D) (x : H) :
    (convEquiv k H z).ofConv x = eval k H x z := convLinearEquiv_apply k H z x

end Convolution

end CatLib.QuantumDouble
