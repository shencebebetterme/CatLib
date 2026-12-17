/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:16:57 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.GammaCoaction
public import CatLib.HopfAlgebra.QuantumDouble.Canonical

/-!
# The dual algebra action on a central representation

Contracting the coaction given by Mathlib's β reverses multiplication.
The inverse antipode on the argument reverses it a second time, giving
the left action of the dual in EGNO §7.14.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open CategoryTheory MonoidalCategory Module WithConv FiniteModuleRep Coalgebra HopfAlgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (Z : Center (FiniteModuleRep k H))
local notation "L" => regular k H
local notation "D" => WithConv (Dual k H)

/-- Transposing the antipode reverses convolution multiplication. -/
theorem dualAntipode_mul (f g : D) :
    dualAntipode k H (f * g) = dualAntipode k H g * dualAntipode k H f := by
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  have e : comul (antipode k x) =
      TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k H H (comul x)) :=
    LinearMap.congr_fun comul_antipode_reverse x
  rw [dualAntipode_apply, LinearMap.convMul_apply, e, LinearMap.convMul_apply]
  generalize comul (R := k) x = t
  induction t with
  | tmul a b => simp [mul_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The antipode of the coopposite dual also reverses multiplication. -/
theorem dualCopAntipode_mul (f g : D) :
    dualCopAntipode k H (f * g) = dualCopAntipode k H g * dualCopAntipode k H f := by
  apply (dualAntipode k H).injective
  rw [dualAntipode_mul]
  simp only [dualCopAntipode, LinearEquiv.apply_symm_apply]

@[simp] theorem dualCopAntipode_one : dualCopAntipode k H 1 = 1 := by
  apply (dualAntipode k H).injective
  rw [dualCopAntipode, LinearEquiv.apply_symm_apply]
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  rw [dualAntipode_apply, LinearMap.convOne_apply, LinearMap.convOne_apply, counit_antipode]

/-- Contracting two successive left coactions amounts to convolution,
in the order in which the contractions are performed. -/
theorem contract_convolution (f g : D) (z : Z.1.V) :
    contract k H Z.1.V (f * g).ofConv (coaction k H Z z) =
      contract k H Z.1.V g.ofConv (coaction k H Z
        (contract k H Z.1.V f.ofConv (coaction k H Z z))) := by
  have decompose (t : H ⊗[k] Z.1.V) :
      contract k H Z.1.V (f * g).ofConv t =
        contract k H Z.1.V g.ofConv (contract k H (H ⊗[k] Z.1.V) f.ofConv
          (TensorProduct.assoc k H H Z.1.V ((comul (R := k)).rTensor Z.1.V t))) := by
    induction t with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a w =>
      rw [contract_tmul, LinearMap.convMul_apply, LinearMap.rTensor_tmul]
      generalize comul (R := k) a = s
      induction s with
      | tmul x y => simp [mul_smul]
      | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, add_smul, ha, hb]
  rw [decompose, coaction_coassoc]
  exact congrArg (contract k H Z.1.V g.ofConv)
    (contract_map k H Z.1.V f.ofConv (coaction k H Z) (coaction k H Z z))

/-- The operators from the crossing respect convolution multiplication. -/
theorem dualOperator_mul (f g : D) :
    dualOperator k H Z (f * g) = dualOperator k H Z f * dualOperator k H Z g := by
  apply LinearMap.ext
  intro z
  rw [dualOperator, dualCopAntipode_mul, LinearMap.comp_apply, contract_convolution]
  rfl

/-- The dual unit is the counit and acts as the identity. -/
theorem dualOperator_one : dualOperator k H Z 1 = 1 := by
  apply LinearMap.ext
  intro z
  rw [dualOperator, dualCopAntipode_one, LinearMap.comp_apply]
  exact coaction_counit k H Z z

/-- The algebra representation of the dual on a central object. -/
def dualAction : D →ₐ[k] Module.End k Z.1.V :=
  AlgHom.ofLinearMap (dualOperatorLinear k H Z) (dualOperator_one k H Z) (dualOperator_mul k H Z)

@[simp] theorem dualAction_apply (φ : D) : dualAction k H Z φ = dualOperator k H Z φ := rfl

end CatLib.QuantumDouble
