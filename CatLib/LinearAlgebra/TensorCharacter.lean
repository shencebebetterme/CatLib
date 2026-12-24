/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:18:04 +08:00
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Mathlib.LinearAlgebra.Trace

/-! # Trace of a finite tensor product

Compute the trace of a tensor product of operators in the tensor
product basis. This includes the empty product. We also record the
pure-tensor tests used to determine a tensor product operator.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Module PiTensorProduct
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable {F J : Type*} [Field F] [Fintype J] {V : J → Type*}
  [∀ j, AddCommGroup (V j)] [∀ j, Module F (V j)]

section
variable {W : Type*} [AddCommGroup W] [Module F W]

omit [Fintype J] in
theorem tensor_linear_ext {f g : (⨂[F] j, V j) →ₗ[F] W}
    (h : ∀ v : ∀ j, V j, f (tprod F v) = g (tprod F v)) : f = g :=
  PiTensorProduct.ext (MultilinearMap.ext h)

end

variable [∀ j, FiniteDimensional F (V j)]

theorem trace_piTensor (a : ∀ j, End F (V j)) :
    LinearMap.trace F _ (PiTensorProduct.map a) = ∏ j, LinearMap.trace F _ (a j) := by
  let b := fun j => Module.finBasis F (V j)
  rw [LinearMap.trace_eq_matrix_trace F (Basis.piTensorProduct b),Matrix.trace]
  conv_rhs =>
    arg 2
    ext j
    rw [LinearMap.trace_eq_matrix_trace F (b j),Matrix.trace]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod,Basis.piTensorProduct_repr_tprod_apply]

theorem tensor_dual_ext {x y : ⨂[F] j, V j}
    (h : ∀ f : ∀ j, Dual F (V j),
      dualDistrib (tprod F f) x = dualDistrib (tprod F f) y) : x = y := by
  let D : (⨂[F] j, Dual F (V j)) ≃ₗ[F] Dual F (⨂[F] j, V j) := dualDistribEquiv
  have e : (Module.evalEquiv F _ x).comp D.toLinearMap = (Module.evalEquiv F _ y).comp D.toLinearMap :=
    tensor_linear_ext h
  apply (Module.evalEquiv F _).injective
  ext f
  obtain ⟨g,rfl⟩ := D.surjective f
  exact LinearMap.congr_fun e g

end CatLib
