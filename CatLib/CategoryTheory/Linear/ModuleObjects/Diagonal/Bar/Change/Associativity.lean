/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:00:20 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Twisted


/-! # Associativity of the inverse twist as a tensor comparison

Everything is expressed in the underlying linear monoidal category. The
external actions on three objects identify the two composites with the
two sides of the inverted twist equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Change
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
variable {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
local notation "𝒱" => Ground k
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H

variable (X Y Z : ModuleObjects k H C)

theorem inverse_equation {x : (T₂)ˣ} (h : TwistEquation k x) :
    firstDelta k H Δ x.inv * firstPair k H x.inv =
      lastDelta k H Δ x.inv * lastPair k H x.inv := by
  have e : Units.map (firstPair k H).toMonoidHom x * Units.map (firstDelta k H Δ).toMonoidHom x =
      Units.map (lastPair k H).toMonoidHom x * Units.map (lastDelta k H Δ).toMonoidHom x :=
    Units.ext h.symm
  exact congrArg Units.inv e

theorem reassociate (p q : T₂) :
    TensorProduct.assoc k H H H (((Δ).toLinearMap.rTensor H q) * (p ⊗ₜ[k] 1)) =
      firstDelta k H Δ q * firstPair k H p := by
  rw [firstPair_eq]
  exact map_mul (Algebra.TensorProduct.assoc k k k H H H) _ _

theorem left_path (p q : T₂) :
    ((external X Y).ρ p).asHom ▷ Z.obj ≫
      ((external (tensor X Y) Z).ρ q).asHom ≫ (α_ X.obj Y.obj Z.obj).hom =
    (α_ X.obj Y.obj Z.obj).hom ≫ ((external X (external Y Z)).ρ
      (firstDelta k H Δ q * firstPair k H p)).asHom := by
  have e : ((external X Y).ρ p).asHom ▷ Z.obj =
      ((external (external X Y) Z).ρ (p ⊗ₜ[k] 1)).asHom := by
    rw [external_tmul, map_one]
    exact (tensorHom_id _ _).symm
  change _ ≫ ((external ((restrict C Δ).obj (external X Y)) Z).ρ q).asHom ≫ _ = _
  rw [e, external_left]
  erw [← Category.assoc, ← End.mul_asHom, ← map_mul, external_assoc]
  rw [reassociate]

theorem right_path (p q : T₂) :
    X.obj ◁ ((external Y Z).ρ p).asHom ≫ ((external X (tensor Y Z)).ρ q).asHom =
      ((external X (external Y Z)).ρ (lastDelta k H Δ q * lastPair k H p)).asHom := by
  have e : X.obj ◁ ((external Y Z).ρ p).asHom =
      ((external X (external Y Z)).ρ (1 ⊗ₜ[k] p)).asHom := by
    rw [external_tmul, map_one]
    exact (id_tensorHom _ _).symm
  change _ ≫ ((external X ((restrict C Δ).obj (external Y Z))).ρ q).asHom = _
  rw [e, external_right]
  erw [← End.mul_asHom, ← map_mul]
  rfl

theorem comparison_assoc {x : (T₂)ˣ} (h : TwistEquation k x) :
    ((external X Y).ρ x.inv).asHom ▷ Z.obj ≫
      ((external (tensor X Y) Z).ρ x.inv).asHom ≫ (α_ X.obj Y.obj Z.obj).hom =
    (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ ((external Y Z).ρ x.inv).asHom ≫
      ((external X (tensor Y Z)).ρ x.inv).asHom := by
  rw [left_path, right_path, inverse_equation h]

end CatLib.ModuleObjects.Diagonal.Bar.Change
