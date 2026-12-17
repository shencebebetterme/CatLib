/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:23:52 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RootFactorCoproduct
public import CatLib.HopfAlgebra.ModuleRep.TensorLegs

/-! # Root factors on three weight modules

Transport both coproduct factorizations to endomorphisms of vector
spaces. All three-body actions use right-associated tensors.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.RootFactor
open WeightModule.RootSeries TensorProduct Finset
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι}
  (X Y Z : WeightModule D) (i : ι)
local notation "A" => ModuleRep.tripleAction X.obj.asModuleRep Y.obj.asModuleRep Z.obj.asModuleRep
local notation "V" => X.obj.V ⊗[k] (Y.obj.V ⊗[k] Z.obj.V)
local notation "W" => X.obj.V ⊗[k] Y.obj.V ⊗[k] Z.obj.V
local notation "α₀" => TensorProduct.assoc k X.obj.V Y.obj.V Z.obj.V

/-- The root factor on the outer two positions, including the torus in the middle. -/
def outerAction (s : Half) (m : ℕ) : Module.End k V := (A) (outer D i s m)

theorem outerAction_tmul (s : Half) (m : ℕ) (x : X.obj.V) (y : Y.obj.V) (z : Z.obj.V) :
    outerAction X Y Z i s m (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      ∑ r ∈ range m, coefficient D i r •
        (X.obj.ρ (dp D .pos i r) x ⊗ₜ[k]
          (Y.obj.ρ (middle D i s ^ r) y ⊗ₜ[k] Z.obj.ρ (dp D .neg i r) z)) := by
  rw [outerAction, outer]
  erw [ModuleRep.tripleAction_apply, map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [outerTerm, map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul]
  rfl

variable (m : ℕ) (hm : coefficient D i m = 0)
local notation "J" => partialSum D i m
include hm

/-- The root factor on `(X ⊗ Y) ⊗ Z`, expressed on right-associated tensors. -/
theorem action_deltaFirst (v : W) :
    (α₀) ((FiniteModuleRep.tensor X.obj Y.obj).tensorAction Z.obj J v) =
      outerAction X Y Z i .pos m ((Y.obj.tensorAction Z.obj J).lTensor X.obj.V ((α₀) v)) := by
  have h := ModuleRep.tensorAction_deltaFirst X.obj.asModuleRep Y.obj.asModuleRep
    Z.obj.asModuleRep J v
  refine h.trans ?_
  change (A) (TensorLeg.deltaFirst (specializedCoproduct D) J) ((α₀) v) = _
  rw [deltaFirst_partialSum D i m hm, map_mul, Module.End.mul_apply,
    ← ModuleRep.tensorAction_lastTwo]
  rfl

/-- The root factor on `X ⊗ (Y ⊗ Z)`, with the inner action on the first two factors. -/
theorem action_deltaLast (v : W) :
    X.obj.tensorAction (FiniteModuleRep.tensor Y.obj Z.obj) J ((α₀) v) =
      outerAction X Y Z i .neg m ((α₀) ((X.obj.tensorAction Y.obj J).rTensor Z.obj.V v)) := by
  have h := ModuleRep.tensorAction_deltaLast X.obj.asModuleRep Y.obj.asModuleRep
    Z.obj.asModuleRep J ((α₀) v)
  refine h.trans ?_
  change (A) (TensorLeg.deltaLast (specializedCoproduct D) J) ((α₀) v) = _
  rw [deltaLast_partialSum D i m hm, map_mul, Module.End.mul_apply]
  exact congrArg ((A) (outer D i .neg m)) (ModuleRep.tensorAction_firstTwo
    X.obj.asModuleRep Y.obj.asModuleRep Z.obj.asModuleRep J v).symm

theorem action_deltaFirst_linear :
    (α₀).toLinearMap ∘ₗ (FiniteModuleRep.tensor X.obj Y.obj).tensorAction Z.obj J =
      outerAction X Y Z i .pos m ∘ₗ (Y.obj.tensorAction Z.obj J).lTensor X.obj.V ∘ₗ
        (α₀).toLinearMap :=
  LinearMap.ext (action_deltaFirst X Y Z i m hm)

theorem action_deltaLast_linear :
    X.obj.tensorAction (FiniteModuleRep.tensor Y.obj Z.obj) J ∘ₗ (α₀).toLinearMap =
      outerAction X Y Z i .neg m ∘ₗ (α₀).toLinearMap ∘ₗ
        (X.obj.tensorAction Y.obj J).rTensor Z.obj.V :=
  LinearMap.ext (action_deltaLast X Y Z i m hm)

end CatLib.QuantumGroup.Lusztig.RootFactor
