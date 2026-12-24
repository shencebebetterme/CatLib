/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:27:11 +08:00
-/
module

public import CatLib.HopfAlgebra.Smash.Equivalence
public import CatLib.HopfAlgebra.QuantumDouble.RegularAction

/-! # The faithful regular action of a smash product
-/

@[expose] public section
noncomputable section
namespace CatLib.SmashProductPresentation
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
open FiniteModuleRep MonObj
open scoped ModuleCat
local notation "C" => FiniteModuleRep k H
variable (A : FiniteModuleRep k H) [MonObj A]
variable [FiniteDimensional k H]
local notation "L" => regular k H
local notation "T" => leftActionMonad (C) A
local notation "P" => CategoryTheory.Functor.obj (Monad.free (T)) (L)
local notation "e₀" => ModuleCat.Hom.hom (FiniteModuleRep.Hom.hom η[A]) (1 : k)
local notation "X" => A.V ⊗[k] H

/-- Act on the free internal module on the regular representation. -/
def operators : (X) →ₗ[k] Module.End k (P).A.V :=
  TensorProduct.lift ((LinearMap.mul k (Module.End k (P).A.V)).compl₁₂
    (act (P)) (P).A.ρ.toLinearMap)

theorem operators_tmul (a : A.V) (h : H) :
    operators A (a ⊗ₜ[k] h) = act (P) a * (P).A.ρ h := rfl

theorem right_generator (h : H) : (P).A.ρ h ((e₀) ⊗ₜ[k] (1 : H)) = (e₀) ⊗ₜ[k] h := by
  have e := ((T).η.app (L)).comm h (1 : H)
  erw [regular_ρ_apply, _root_.mul_one] at e
  exact e.symm

theorem left_generator (a : A.V) (h : H) :
    act (P) a ((e₀) ⊗ₜ[k] h) = a ⊗ₜ[k] h := by
  have e := (T).right_unit (L)
  exact congrArg (fun f => f.hom.hom (a ⊗ₜ[k] h)) e

theorem operators_generator (z : X) : operators A z ((e₀) ⊗ₜ[k] (1 : H)) = z := by
  induction z with
  | tmul a h => rw [operators_tmul, Module.End.mul_apply, right_generator, left_generator]
  | add z w hz hw => rw [map_add, LinearMap.add_apply, hz, hw]

theorem operators_injective : Function.Injective (operators A) :=
  Function.LeftInverse.injective (g := fun f : Module.End k (P).A.V => f ((e₀) ⊗ₜ[k] (1 : H))) (operators_generator A)

end CatLib.SmashProductPresentation
