/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:24:19 +08:00
-/
import CatLib.HopfAlgebra.Quantum.RootFactorLegs

/-! # Both coproducts of the finite root factor, and their actions -/

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig RootFactor
open scoped TensorProduct
noncomputable section
variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι}
  (X Y Z : WeightModule D) (i : ι) (m : ℕ) (hm : WeightModule.RootSeries.coefficient D i m = 0)
local notation "α₀" => TensorProduct.assoc k X.obj.V Y.obj.V Z.obj.V
local notation "J" => partialSum D i m

include hm

example :
    TensorLeg.deltaFirst (specializedCoproduct D) J =
      outer D i .pos m * TensorLeg.lastTwo J :=
  deltaFirst_partialSum D i m hm

example :
    TensorLeg.deltaLast (specializedCoproduct D) J =
      outer D i .neg m * TensorLeg.firstTwo J :=
  deltaLast_partialSum D i m hm

example (x : X.obj.V) (y : Y.obj.V) (z : Z.obj.V) :
    (α₀) ((FiniteModuleRep.tensor X.obj Y.obj).tensorAction Z.obj J
      (x ⊗ₜ[k] y ⊗ₜ[k] z)) =
      outerAction X Y Z i .pos m (x ⊗ₜ[k] Y.obj.tensorAction Z.obj J (y ⊗ₜ[k] z)) :=
  action_deltaFirst X Y Z i m hm (x ⊗ₜ[k] y ⊗ₜ[k] z)

example (x : X.obj.V) (y : Y.obj.V) (z : Z.obj.V) :
    X.obj.tensorAction (FiniteModuleRep.tensor Y.obj Z.obj) J
      (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      outerAction X Y Z i .neg m ((α₀) (X.obj.tensorAction Y.obj J (x ⊗ₜ[k] y) ⊗ₜ[k] z)) :=
  action_deltaLast X Y Z i m hm (x ⊗ₜ[k] y ⊗ₜ[k] z)

#print axioms RootFactor.deltaFirst_partialSum
#print axioms RootFactor.deltaLast_partialSum
#print axioms RootFactor.outerAction_tmul
#print axioms RootFactor.action_deltaFirst_linear
#print axioms RootFactor.action_deltaLast_linear
