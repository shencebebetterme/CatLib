/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:20:16 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.Generators
public import CatLib.HopfAlgebra.QuantumDouble.GammaAction

/-! # The dual algebra in the reconstructed quantum double -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open CategoryTheory WithConv
open scoped TensorProduct RingTheory.LinearMap
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)

/-- Matrix coefficients of the half-braiding respect convolution multiplication. -/
def ofDual : D →ₐ[k] reconstructed k H :=
  AlgHom.ofLinearMap (ofDualLinear k H)
    (action_ext k H fun Z z => LinearMap.congr_fun (dualOperator_one k H Z) z)
    (fun f g => action_ext k H fun Z z => LinearMap.congr_fun (dualOperator_mul k H Z f g) z)

@[simp] theorem ofDual_toLinearMap : (ofDual k H).toLinearMap = ofDualLinear k H := rfl

@[simp] theorem ofDual_apply (φ : D) (Z : Center (FiniteModuleRep k H)) (z : Z.1.V) :
    ((ofDual k H φ).asHom.app Z).hom z = dualOperator k H Z φ z := rfl

/-- Ordered products of the two algebra maps. -/
theorem ordered_eq_mul (a : H) (φ : D) :
    ordered k H (a ⊗ₜ[k] φ) = ofAlgebra k H a * ofDual k H φ := rfl

end CatLib.QuantumDouble
