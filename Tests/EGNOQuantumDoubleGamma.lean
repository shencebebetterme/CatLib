/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:19:51 +08:00
-/
import CatLib.HopfAlgebra.QuantumDouble.Gamma

/-! EGNO §7.14. The action recovered from a half-braiding and its two crossing formulas. -/

noncomputable section

open CategoryTheory MonoidalCategory Module WithConv CatLib CatLib.QuantumDouble
open scoped TensorProduct RingTheory.LinearMap

universe u

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  (Z : Center (FiniteModuleRep k H)) (X : FiniteModuleRep k H)
local notation "D" => WithConv (Dual k H)

example : D →ₐ[k] Module.End k Z.1.V := dualAction k H Z

example (f g : D) (z : Z.1.V) :
    dualOperator k H Z (f * g) z = dualOperator k H Z f (dualOperator k H Z g z) :=
  LinearMap.congr_fun (dualOperator_mul k H Z f g) z

example (z : Z.1.V) : dualOperator k H Z 1 z = z :=
  LinearMap.congr_fun (dualOperator_one k H Z) z

example (z : Z.1.V) (x : X.V) :
    (Z.2.β X).hom.hom.hom (z ⊗ₜ[k] x) =
      canonicalAction k H Z X (canonical k H).inv (x ⊗ₜ[k] z) :=
  beta_eq_canonical_inv k H Z X z x

example (x : X.V) (z : Z.1.V) :
    (Z.2.β X).inv.hom.hom (x ⊗ₜ[k] z) =
      TensorProduct.comm k X.V Z.1.V (canonicalAction k H Z X (canonical k H).val (x ⊗ₜ[k] z)) :=
  gamma_apply k H Z X x z

example (f : D) (z : Z.1.V) :
    dualOperator k H Z f z = contract k H Z.1.V f.ofConv
      (TensorProduct.comm k Z.1.V H
        ((Z.2.β (FiniteModuleRep.regular k H)).inv.hom.hom ((1 : H) ⊗ₜ[k] z))) :=
  dualOperator_eq_gamma k H Z f z

#print axioms CatLib.QuantumDouble.beta_apply
#print axioms CatLib.QuantumDouble.coaction_counit
#print axioms CatLib.QuantumDouble.coaction_coassoc
#print axioms CatLib.QuantumDouble.dualOperator_mul
#print axioms CatLib.QuantumDouble.dualOperator_one
#print axioms CatLib.QuantumDouble.dualAction
#print axioms CatLib.QuantumDouble.beta_eq_canonical_inv
#print axioms CatLib.QuantumDouble.gamma_apply
#print axioms CatLib.QuantumDouble.dualOperator_eq_gamma
