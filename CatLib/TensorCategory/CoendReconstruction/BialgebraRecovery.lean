/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:46:13 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.CoalgebraEquiv
public import CatLib.TensorCategory.CoendReconstruction.Bialgebra
public import CatLib.HopfAlgebra.ComoduleTensor.Monoidal

/-! # Recovery of the original bialgebra from its comodules (EGNO 5.4.1) -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule
open CategoryTheory Limits MatrixCoefficient WithConv RightCoaction finiteRational
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H]
local notation "D" => WithConv (H →ₗ[k] k)
local notation "U" => forget k H
variable [HasCoend (bifunctor (forget k H))]
local notation "Q" => Coend (forget k H)

/-- A coefficient is obtained by contracting the vector-space leg of the coaction. -/
theorem recoverCoeff_eq (X : FiniteRightComodule k H) (φ : Module.Dual k X.obj) (x : X.obj) :
    recoverCoeff k H (coeff U X φ x) = contractLeft H φ (X.coaction.coact x) := by
  apply functional_ext k H
  intro a
  rw [recoverCoeff_coeff, ← contract_coact (WithConv.linearEquiv k _) X a x]
  change φ (contract X.obj a.ofConv (X.coaction.coact x)) = _
  induction X.coaction.coact x using TensorProduct.inductionOn with
  | tmul y c => simp [mul_comm]
  | add _ _ ha hb => simp only [map_add, ha, hb]

omit [HasCoend (bifunctor (forget k H))] in
/-- Combining two coactions multiplies the corresponding coefficients in the given order. -/
theorem contractLeft_combine (X Y : FiniteRightComodule k H)
    (φ : Module.Dual k X.obj) (ψ : Module.Dual k Y.obj)
    (z : X.obj ⊗[k] H) (t : Y.obj ⊗[k] H) :
    contractLeft H (tensorForm U X Y φ ψ)
        ((tensorEquiv X Y).symm.toLinearMap.rTensor H (combine z t)) =
      contractLeft H φ z * contractLeft H ψ t := by
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, add_mul, ha, hb]
  | tmul x a =>
    induction t using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [map_add, mul_add, ha, hb]
    | tmul y b =>
      rw [combine_tmul, LinearMap.rTensor_tmul, contractLeft_tmul, contractLeft_tmul,
        contractLeft_tmul]
      change tensorForm U X Y φ ψ ((Functor.LaxMonoidal.μ U X Y).hom (x ⊗ₜ[k] y)) •
        (a * b) = _
      rw [tensorForm_apply, smul_mul_assoc, mul_smul_comm, mul_smul]
      rfl

theorem recoverCoeff_mul (z t : Q) :
    recoverCoeff k H (z * t) = recoverCoeff k H z * recoverCoeff k H t := by
  obtain ⟨X, φ, x, rfl⟩ := exists_coeff U z
  obtain ⟨Y, ψ, y, rfl⟩ := exists_coeff U t
  rw [coeff_mul_coeff, recoverCoeff_eq, recoverCoeff_eq, recoverCoeff_eq]
  change contractLeft H (tensorForm U X Y φ ψ)
    ((tensor X Y).coaction.coact ((tensorEquiv X Y).symm (x ⊗ₜ[k] y))) = _
  rw [tensor_coact]
  exact contractLeft_combine k H X Y φ ψ _ _

/-- The inverse of the coend assignment sends a bialgebra to its category
of finite-dimensional right comodules and the forgetful functor. -/
def coendBialgEquiv : Q ≃ₐc[k] H where
  toCoalgEquiv := coendEquiv k H
  map_mul' := recoverCoeff_mul k H

end CatLib.FiniteRightComodule
