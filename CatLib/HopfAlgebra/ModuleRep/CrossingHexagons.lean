/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:53:43 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.Crossing

/-! # The two hexagons on the underlying tensor products

Before imposing the quasitriangular equations, two crossings act by
R₁₃R₁₂ or R₁₃R₂₃ followed by the corresponding permutation.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleRep
open TensorProduct TensorLeg
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Bialgebra k H]
variable (X Y Z : ModuleRep k H)
local notation "α" => TensorProduct.assoc k X.V Y.V Z.V
local notation "act" => tripleAction X Y Z

/-- Move the first module to the last position. -/
def rotateLeft : (X.V ⊗[k] (Y.V ⊗[k] Z.V)) ≃ₗ[k] (Y.V ⊗[k] (Z.V ⊗[k] X.V)) :=
  (TensorProduct.comm k X.V (Y.V ⊗[k] Z.V)).trans (TensorProduct.assoc k Y.V Z.V X.V)

/-- Move the last module to the first position, with the output associated to the left. -/
def rotateRight : (X.V ⊗[k] (Y.V ⊗[k] Z.V)) ≃ₗ[k] ((Z.V ⊗[k] X.V) ⊗[k] Y.V) :=
  (α).symm.trans ((TensorProduct.comm k (X.V ⊗[k] Y.V) Z.V).trans
    (TensorProduct.assoc k Z.V X.V Y.V).symm)

theorem cross_forward (p q : H ⊗[k] H) (x : X.V) (y : Y.V) (z : Z.V) :
    (cross X Z q).lTensor Y.V (TensorProduct.assoc k Y.V X.V Z.V
      ((cross X Y p).rTensor Z.V (x ⊗ₜ[k] y ⊗ₜ[k] z))) =
      rotateLeft X Y Z (act (outerTwo q * firstTwo p) (x ⊗ₜ[k] (y ⊗ₜ[k] z))) := by
  induction p with
  | add a b ha hb =>
    simp only [cross_add, LinearMap.rTensor_add, LinearMap.add_apply, map_add, mul_add, ha, hb]
  | tmul a b =>
    induction q with
    | add c d hc hd =>
      simp only [cross_add, LinearMap.lTensor_add, LinearMap.add_apply, map_add, add_mul, hc, hd]
    | tmul c d =>
      simp [rotateLeft, tripleAction_apply, firstTwo, Algebra.TensorProduct.tmul_mul_tmul]

theorem cross_reverse (p q : H ⊗[k] H) (x : X.V) (y : Y.V) (z : Z.V) :
    (cross X Z q).rTensor Y.V ((TensorProduct.assoc k X.V Z.V Y.V).symm
      ((cross Y Z p).lTensor X.V (x ⊗ₜ[k] (y ⊗ₜ[k] z)))) =
      rotateRight X Y Z (act (outerTwo q * lastTwo p) (x ⊗ₜ[k] (y ⊗ₜ[k] z))) := by
  induction p with
  | add a b ha hb =>
    simp only [cross_add, LinearMap.lTensor_add, LinearMap.add_apply, map_add, mul_add, ha, hb]
  | tmul a b =>
    induction q with
    | add c d hc hd =>
      simp only [cross_add, LinearMap.rTensor_add, LinearMap.add_apply, map_add, add_mul, hc, hd]
    | tmul c d =>
      simp [rotateRight, tripleAction_apply, lastTwo, Algebra.TensorProduct.tmul_mul_tmul]

end CatLib.ModuleRep
