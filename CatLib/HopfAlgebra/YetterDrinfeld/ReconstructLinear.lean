/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:32:03 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.ReconstructTensor
public import CatLib.TensorCategory.CoendReconstruction.BialgebraRecovery
public import CatLib.CategoryTheory.Abelian.PointedColimit

/-! # Recovering the linear action from the center (EGNO 7.15.3)

Contracting the crossing with a covector gives an operator on the central
object. Naturality is exactly the relation needed to descend these operators
to the coend. The recovery isomorphism of §5.4.1 identifies this coend with
the original bialgebra, even in infinite dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld

open CategoryTheory Limits MonoidalCategory FiniteRightComodule MatrixCoefficient
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H] (Z : Center (FiniteRightComodule k H))

local notation "C" => FiniteRightComodule k H
local notation "U" => FiniteRightComodule.forget k H

/-- Every element of a bialgebra is a single coefficient of a finite comodule. -/
theorem exists_coefficient (h : H) :
    ∃ (X : C) (φ : Module.Dual k X.obj) (x : X.obj), h = contractLeft H φ (X.coaction.coact x) := by
  let := MatrixCoefficient.hasCoend U
  obtain ⟨t, rfl⟩ := recoverCoeff_surjective k H h
  obtain ⟨X, φ, x, rfl⟩ := exists_coeff U t
  exact ⟨X, φ, x, recoverCoeff_eq k H X φ x⟩

/-- Contract the output comodule leg of γ with a covector. -/
def coefficientOperator (X : C) :
    Module.Dual k X.obj →ₗ[k] X.obj →ₗ[k] Module.End k Z.1.obj where
  toFun φ := TensorProduct.curry (finiteRational.contract Z.1.obj φ ∘ₗ gamma k H Z X)
  map_add' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => finiteRational.contract_add _ _ _
  map_smul' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => finiteRational.contract_smul _ _ _

theorem coefficientOperator_relation (X Y : C) (f : X ⟶ Y) (φ : Module.Dual k Y.obj)
    (x : X.obj) :
    coefficientOperator k H Z X ((linear f).dualMap φ) x =
      coefficientOperator k H Z Y φ (linear f x) := by
  apply LinearMap.ext
  intro z
  change finiteRational.contract Z.1.obj ((linear f).dualMap φ) (gamma k H Z X (x ⊗ₜ[k] z)) =
    finiteRational.contract Z.1.obj φ (gamma k H Z Y (linear f x ⊗ₜ[k] z))
  rw [gamma_naturality]
  induction gamma k H Z X (x ⊗ₜ[k] z) using TensorProduct.inductionOn with
  | tmul w y => rfl
  | add t s ht hs => simp only [map_add, ht, hs]

/-- The operator attached to an element of the bialgebra by coend descent. -/
def linearAction : H →ₗ[k] Module.End k Z.1.obj :=
  letI := MatrixCoefficient.hasCoend U
  liftCoeff U (coefficientOperator k H Z) (coefficientOperator_relation k H Z) ∘ₗ
    (coendEquiv k H).toLinearEquiv.symm.toLinearMap

/-- On each coefficient this is the original contracted crossing. -/
theorem linearAction_contract (X : C) (φ : Module.Dual k X.obj) (x : X.obj) (z : Z.1.obj) :
    linearAction k H Z (contractLeft H φ (X.coaction.coact x)) z =
      finiteRational.contract Z.1.obj φ (gamma k H Z X (x ⊗ₜ[k] z)) := by
  let := MatrixCoefficient.hasCoend U
  rw [← recoverCoeff_eq k H X φ x]
  let e := (coendEquiv k H).toLinearEquiv
  change liftCoeff U (coefficientOperator k H Z) (coefficientOperator_relation k H Z)
    (e.symm (e (coeff U X φ x))) z = _
  rw [e.symm_apply_apply, liftCoeff_coeff]
  rfl

/-- The action reconstructs γ on all vectors, not just on scalar coefficients. -/
theorem gamma_linearAction (X : C) (x : X.obj) (z : Z.1.obj) :
    gamma k H Z X (x ⊗ₜ[k] z) =
      actionTensor k H (linearAction k H Z) z (X.coaction.coact x) := by
  apply finiteRational.contract_ext
  intro φ
  rw [contract_actionTensor, linearAction_contract]

/-- The reconstruction is unique among all linear operator families. -/
theorem linearAction_unique (ρ : H →ₗ[k] Module.End k Z.1.obj)
    (h : ∀ (X : C) (x : X.obj) (z : Z.1.obj),
      gamma k H Z X (x ⊗ₜ[k] z) = actionTensor k H ρ z (X.coaction.coact x)) :
    ρ = linearAction k H Z := by
  apply LinearMap.ext
  intro a
  obtain ⟨X, φ, x, rfl⟩ := exists_coefficient k H a
  apply LinearMap.ext
  intro z
  rw [linearAction_contract, h, contract_actionTensor]

end CatLib.YetterDrinfeld
