/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:32:41 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.LeftComoduleBasic
public import CatLib.HopfAlgebra.ComoduleTensor.Rigidity

/-! # The tensor product of left comodules (EGNO §7.15)

The right-comodule category of the coopposite has the required tensor
product. On the left coaction the coefficients multiply in their original
order. In particular no commutativity hypothesis is involved.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory TensorProduct
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

namespace LeftCoaction

variable {k K V W : Type*} [Field k] [Ring K] [Algebra k K]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Multiply the coefficients of two left comodules and tensor their vectors. -/
def combine : K ⊗[k] V →ₗ[k] K ⊗[k] W →ₗ[k] K ⊗[k] (V ⊗[k] W) :=
  TensorProduct.curry ((LinearMap.mul' k K).rTensor _ ∘ₗ
    (tensorTensorTensorComm k K V K W).toLinearMap)

@[simp] theorem combine_tmul (a : K) (x : V) (b : K) (y : W) :
    combine (a ⊗ₜ[k] x) (b ⊗ₜ[k] y) = (a * b) ⊗ₜ[k] (x ⊗ₜ[k] y) := rfl

/-- Flipping both coactions is compatible with either tensor convention. -/
theorem combine_comm (s : V ⊗[k] K) (t : W ⊗[k] K) :
    TensorProduct.comm k (V ⊗[k] W) K (RightCoaction.combine s t) =
      combine (TensorProduct.comm k V K s) (TensorProduct.comm k W K t) := by
  induction s with
  | tmul x a => induction t <;> simp_all
  | add s u hs hu => simp [hs, hu]

end LeftCoaction

namespace FiniteRightComodule

universe u
variable {k K : Type u} [Field k] [Ring K] [Bialgebra k K]
    (X Y : FiniteRightComodule k (Coopposite K))

/-- The left coaction on a pure tensor is
`x₋₁ y₋₁ ⊗ (x₀ ⊗ y₀)`, with the usual sum understood. -/
theorem tensor_leftCoact (x : X.obj) (y : Y.obj) :
    (X ⊗ Y).leftCoaction.coact ((tensorEquiv X Y).symm (x ⊗ₜ[k] y)) =
      (tensorEquiv X Y).symm.toLinearMap.lTensor K
        (LeftCoaction.combine (X.leftCoaction.coact x) (Y.leftCoaction.coact y)) := by
  change TensorProduct.comm k (tensor X Y).obj (Coopposite K)
    ((tensor X Y).coaction.coact ((tensorEquiv X Y).symm (x ⊗ₜ[k] y))) = _
  rw [tensor_coact, LinearMap.rTensor, ← TensorProduct.map_comm, ← LinearMap.lTensor,
    LeftCoaction.combine_comm]
  rfl

/-- Transport the formula to the vector-space tensor product on the output as well. -/
theorem tensorEquiv_leftCoact (x : X.obj) (y : Y.obj) :
    (tensorEquiv X Y).toLinearMap.lTensor K
        ((X ⊗ Y).leftCoaction.coact ((tensorEquiv X Y).symm (x ⊗ₜ[k] y))) =
      LeftCoaction.combine (X.leftCoaction.coact x) (Y.leftCoaction.coact y) := by
  rw [tensor_leftCoact, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    LinearEquiv.comp_symm]
  simp

/-- The unit coaction has constant coefficient one. -/
theorem unit_leftCoact (k K : Type u) [Field k] [Ring K] [Bialgebra k K] (r : k) :
    (unit k (Coopposite K)).leftCoaction.coact ((unitEquiv k (Coopposite K)).symm r) =
      (1 : K) ⊗ₜ[k] (unitEquiv k (Coopposite K)).symm r := by
  change TensorProduct.comm k _ (Coopposite K)
    ((unit k (Coopposite K)).coaction.coact ((unitEquiv k (Coopposite K)).symm r)) = _
  rw [unit_coact, comm_tmul]

end FiniteRightComodule

universe u
/-- The tensor category of finite left comodules of an EGNO Hopf algebra.
Only the comodules must be finite dimensional. -/
abbrev leftComoduleTensorCategory {k K : Type u} [Field k] [Ring K] [HopfAlgebra k K]
    (h : HasBijectiveAntipode k K) :
    TensorCategory k (FiniteRightComodule k (Coopposite K)) := by
  letI := Coopposite.hopfAlgebra h
  exact FiniteRightComodule.tensorCategory (Coopposite.antipode_bijective h)

end CatLib
