/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:13:51 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.CanonicalAntipodes
public import CatLib.HopfAlgebra.QuantumDouble.RegularAction
public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Center

/-! # Matrix coefficients of a central representation

Mathlib's half-braiding β is inverse to the crossing γ of EGNO (7.44).
The inverse antipode in the formula below undoes the antipode in (7.45).
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open CategoryTheory MonoidalCategory Module WithConv FiniteModuleRep
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k]

section
variable [AddCommGroup H] [Module k H] (V : Type u) [AddCommGroup V] [Module k V]

/-- Contract the first tensor factor against a functional. -/
def contract (φ : Dual k H) : H ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ φ.rTensor V

@[simp] theorem contract_tmul (φ : Dual k H) (h : H) (z : V) :
    contract k H V φ (h ⊗ₜ[k] z) = φ h • z := rfl

theorem contract_map {W : Type u} [AddCommGroup W] [Module k W]
    (φ : Dual k H) (g : V →ₗ[k] W) (t : H ⊗[k] V) :
    contract k H W φ (TensorProduct.map LinearMap.id g t) = g (contract k H V φ t) := by
  induction t with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]
end

variable [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (Z : Center (FiniteModuleRep k H))
local notation "D" => WithConv (Dual k H)

/-- Evaluate the half-braiding on the free rank-one module at its generator. -/
def coaction : Z.1.V →ₗ[k] H ⊗[k] Z.1.V :=
  (Z.2.β (regular k H)).hom.hom.hom ∘ₗ (TensorProduct.mk k Z.1.V H).flip (1 : H)

theorem coaction_apply (z : Z.1.V) :
    coaction k H Z z = (Z.2.β (regular k H)).hom.hom.hom (z ⊗ₜ[k] (1 : H)) := rfl

theorem coaction_naturality {W : Center (FiniteModuleRep k H)} (f : Z ⟶ W) (z : Z.1.V) :
    coaction k H W (f.f.hom.hom z) =
      TensorProduct.map LinearMap.id f.f.hom.hom (coaction k H Z z) := by
  have e := congrArg (fun g : Z.1 ⊗ regular k H ⟶ regular k H ⊗ W.1 =>
    g.hom.hom (z ⊗ₜ[k] (1 : H))) (f.comm (regular k H))
  exact e

/-- The dual generator acts through the inverse of the crossing β. -/
def dualOperator (φ : D) : Module.End k Z.1.V :=
  contract k H Z.1.V (dualCopAntipode k H φ).ofConv ∘ₗ coaction k H Z

theorem dualOperator_naturality {W : Center (FiniteModuleRep k H)} (f : Z ⟶ W)
    (φ : D) (z : Z.1.V) :
    dualOperator k H W φ (f.f.hom.hom z) = f.f.hom.hom (dualOperator k H Z φ z) := by
  simp only [dualOperator, LinearMap.comp_apply, coaction_naturality, contract_map]

/-- Linearity in the functional, separately from the action in the second variable. -/
def dualOperatorLinear : D →ₗ[k] Module.End k Z.1.V where
  toFun := dualOperator k H Z
  map_add' f g := by
    apply LinearMap.ext
    intro z
    simp only [dualOperator, LinearMap.add_apply, LinearMap.comp_apply, map_add, ofConv_add]
    generalize coaction k H Z z = t
    induction t with
    | tmul a b => simp [add_smul]
    | add x y hx hy => simp only [map_add, hx, hy]; abel
  map_smul' c f := by
    apply LinearMap.ext
    intro z
    simp only [dualOperator, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, ofConv_smul,
      RingHom.id_apply]
    generalize coaction k H Z z = t
    induction t with
    | tmul a b => simp [smul_smul]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]

end CatLib.QuantumDouble
