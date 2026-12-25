/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:49:07 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Lift
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.RingTheory.TensorProduct.Maps


/-! # External tensor products of actions in a linear monoidal category

The two coefficient algebras may differ and need not be commutative.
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
  {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]

variable (X : ModuleObjects k A C) (Y : ModuleObjects k B C)

def first : A →ₐ[k] End (X.obj ⊗ Y.obj) :=
  (mapEnd k (tensorRight Y.obj) _).comp X.ρ

def last : B →ₐ[k] End (X.obj ⊗ Y.obj) :=
  (mapEnd k (tensorLeft X.obj) _).comp Y.ρ

theorem interchange (a : A) (b : B) : Commute (first X Y a) (last X Y b) :=
  End.ext (whisker_exchange (X.ρ a).asHom (Y.ρ b).asHom)

/-- Tensor the two objects, letting each algebra act on its own side. -/
def external : ModuleObjects k (A ⊗[k] B) C :=
  ⟨X.obj ⊗ Y.obj, Algebra.TensorProduct.lift (first X Y) (last X Y) (interchange X Y)⟩

@[simp] theorem external_tmul (a : A) (b : B) :
    ((external X Y).ρ (a ⊗ₜ[k] b)).asHom = (X.ρ a).asHom ⊗ₘ (Y.ρ b).asHom :=
  (tensorHom_def' _ _).symm

variable {X Y} {X' : ModuleObjects k A C} {Y' : ModuleObjects k B C}

theorem external_comm (f : X ⟶ X') (g : Y ⟶ Y') (p : A ⊗[k] B) :
    ((external X Y).ρ p).asHom ≫ (hom f ⊗ₘ hom g) =
      (hom f ⊗ₘ hom g) ≫ ((external X' Y').ρ p).asHom := by
  induction p using TensorProduct.inductionOn with
  | tmul a b =>
    rw [external_tmul, external_tmul, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, comm, comm]
  | add p q hp hq =>
    rw [map_add, map_add, End.add_asHom, End.add_asHom,
      Preadditive.add_comp, Preadditive.comp_add, hp, hq]

/-- Tensor products of intertwining maps. -/
def externalMap (f : X ⟶ X') (g : Y ⟶ Y') : external X Y ⟶ external X' Y' :=
  ⟨hom f ⊗ₘ hom g, external_comm f g⟩

end CatLib.ModuleObjects.Diagonal
