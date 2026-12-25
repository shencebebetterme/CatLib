/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:50:19 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Association
public import CatLib.CategoryTheory.Linear.ModuleObjects.Change
public import Mathlib.RingTheory.Bialgebra.Basic


/-! # Diagonal action of a bialgebra on a monoidal product

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001), §8.
Only the associators and unitors of the ground category enter the construction.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k : Type*} [CommRing k]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {H : Type*} [Ring H] [Bialgebra k H]
open Coalgebra

/-- The counit action. -/
def unit (k H C : Type*) [CommRing k] [Ring H] [Bialgebra k H] [Category* C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] : ModuleObjects k H C :=
  (restrict C (Bialgebra.counitAlgHom k H)).obj (base k C)

variable (X Y Z : ModuleObjects k H C)

/-- The coproduct acts on the two factors. -/
def tensor : ModuleObjects k H C :=
  (restrict C (Bialgebra.comulAlgHom k H)).obj (external X Y)

theorem tensor_ρ (a : H) : (tensor X Y).ρ a = (external X Y).ρ (comul (R := k) a) := rfl

theorem left_action (a : H) : ((tensor (unit k H C) X).ρ a).asHom =
    ((external (base k C) X).ρ (1 ⊗ₜ[k] a)).asHom := by
  rw [tensor_ρ]
  unfold unit
  rw [external_left]
  exact congrArg (fun t => ((external (base k C) X).ρ t).asHom) (rTensor_counit_comul a)

theorem right_action (a : H) : ((tensor X (unit k H C)).ρ a).asHom =
    ((external X (base k C)).ρ (a ⊗ₜ[k] 1)).asHom := by
  rw [tensor_ρ]
  unfold unit
  rw [external_right]
  exact congrArg (fun t => ((external X (base k C)).ρ t).asHom) (lTensor_counit_comul a)

theorem assoc_action (a : H) :
    ((tensor (tensor X Y) Z).ρ a).asHom ≫ (α_ X.obj Y.obj Z.obj).hom =
      (α_ X.obj Y.obj Z.obj).hom ≫ ((tensor X (tensor Y Z)).ρ a).asHom := by
  rw [tensor_ρ, tensor_ρ]
  unfold tensor
  rw [external_left, external_right, external_assoc]
  change _ ≫ ((external X (external Y Z)).ρ
    (TensorProduct.assoc k H H H (comul.rTensor H (comul a)))).asHom = _
  rw [coassoc_apply]
  rfl

def associator : tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) :=
  isoOfUnderlying (α_ X.obj Y.obj Z.obj) (assoc_action X Y Z)

def left : tensor (unit k H C) X ≅ X :=
  isoOfUnderlying (λ_ X.obj) (fun a => by rw [left_action, external_lid])

def right : tensor X (unit k H C) ≅ X :=
  isoOfUnderlying (ρ_ X.obj) (fun a => by rw [right_action, external_rid])

variable {X Y} {X' Y' : ModuleObjects k H C}

def map (f : X ⟶ X') (g : Y ⟶ Y') : tensor X Y ⟶ tensor X' Y' :=
  (restrict C (Bialgebra.comulAlgHom k H)).map (externalMap f g)

end CatLib.ModuleObjects.Diagonal
