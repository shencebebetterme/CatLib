/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:24:43 +08:00
-/
module

public import CatLib.LinearAlgebra.TensorCharacter

/-! # Tensor moments and their traces

Converting a scalar identity on arbitrary pure tensors to an operator
identity only requires a perfect pairing in each factor. We give this
step and the trace calculation independently of their application to
fusion rings.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorMoments
open Module PiTensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F I J : Type*} [Field F] [Fintype I] [Fintype J]
  {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module F (V j)]
  [∀ j, FiniteDimensional F (V j)]
  {W : J → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module F (W j)]
  (D : ∀ j, W j ≃ₗ[F] Dual F (V j))

def pairing : (⨂[F] j, W j) ≃ₗ[F] Dual F (⨂[F] j, V j) :=
  (PiTensorProduct.congr D).trans dualDistribEquiv

theorem pairing_tprod (w : ∀ j, W j) :
    pairing D (tprod F w) = dualDistrib (tprod F (fun j => D j (w j))) := by
  rw [pairing,LinearEquiv.trans_apply,congr_tprod]
  rfl

/-- The operator determined by the bilinear form in the given duality. -/
def operator (B : (⨂[F] j, V j) →ₗ[F] Dual F (⨂[F] j, W j)) :
    Module.End F (⨂[F] j, V j) :=
  (Module.evalEquiv F _).symm.toLinearMap.comp
    ((pairing D).symm.toLinearMap.dualMap.comp B)

theorem operator_apply (B : (⨂[F] j, V j) →ₗ[F] Dual F (⨂[F] j, W j))
    (x : ⨂[F] j, V j) (y : ⨂[F] j, W j) :
    pairing D y (operator D B x) = B x y := by
  change Module.evalEquiv F _ (operator D B x) (pairing D y) = _
  rw [operator,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    LinearMap.comp_apply,LinearMap.dualMap_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

variable (d : I → F) (A : I → ∀ j, End F (V j)) (G : F) (K : End F (⨂[F] j, V j))

theorem of_coefficients (h : ∀ (w : ∀ j, W j) (v : ∀ j, V j),
    ∑ i, d i ^ 2 * ∏ j, D j (w j) (A i j (v j)) / d i =
    G * pairing D (tprod F w) (K (tprod F v))) :
    ∑ i, d i ^ 2 • PiTensorProduct.map (fun j => (d i)⁻¹ • A i j) = G • K := by
  apply tensor_linear_ext
  intro v
  apply tensor_dual_ext
  intro f
  let w := fun j => (D j).symm (f j)
  have e : (fun j => D j (w j)) = f := funext fun j => (D j).apply_symm_apply _
  have a := h w v
  rw [pairing_tprod,e] at a
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_tprod,map_sum,map_smul,
    smul_eq_mul,dualDistrib_apply]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) a
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [← show D j (w j) = f j from congrFun e j,div_eq_mul_inv,mul_comm]

theorem trace (h : ∑ i, d i ^ 2 • PiTensorProduct.map (fun j => (d i)⁻¹ • A i j) = G • K)
    (T : ∀ j, End F (V j)) :
    ∑ i, d i ^ 2 * ∏ j, LinearMap.trace F _ (T j * A i j) / d i =
    G * LinearMap.trace F _ (K * PiTensorProduct.map T) := by
  rw [LinearMap.trace_mul_comm F K,← smul_eq_mul,← map_smul,← mul_smul_comm,
    ← h,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm,map_smul,smul_eq_mul,← PiTensorProduct.map_mul,trace_piTensor]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_smul_comm,map_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]

end CatLib.TensorMoments
