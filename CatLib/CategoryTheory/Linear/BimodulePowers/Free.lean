/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:15:24 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Products


/-! # The free bimodule on one vector

The external regular bimodule is R ⊗ R. Tensoring over R with it
on the left is ordinary tensoring over k with R.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
local notation "𝓜" => Modules k R
local notation "𝒱" => ground k
local notation "A" => object k R

variable (k R)

/-- The free bimodule of rank one. -/
def free : Modules k R :=
  Frobenius.Hochschild.freeRightBimod (A) (MonObj.mul (X := A))
    (MonObj.one_mul (A)) (MonObj.mul_assoc (A))

def generator : (free k R).X := (1 : R) ⊗ₜ[k] (1 : R)

/-- The inclusion r ↦ r ⊗ 1. -/
def insert : (A) ⟶ (free k R).X :=
  ModuleCat.ofHom ((TensorProduct.mk k R R).flip 1)

variable {k R}

theorem free_left (a b c : R) :
    left (free k R) a (b ⊗ₜ[k] c) = (a * b) ⊗ₜ[k] c := rfl

theorem free_right (a b c : R) :
    right (free k R) a (b ⊗ₜ[k] c) = b ⊗ₜ[k] (c * a) := rfl

variable (k R) in
theorem free_lift :
    BimoduleCenter.rightLift (free k R) (insert k R) = 𝟙 _ := by
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun a b => ?_
  change (a ⊗ₜ[k] ((1 : R) * b)) = _
  rw [one_mul]
  rfl

instance : IsIso (BimoduleCenter.rightLift (free k R) (insert k R)) := by
  rw [free_lift]
  infer_instance

variable (M : Modules k R)

/-- Balancing with the outer bimodule removes one free factor. -/
def front : (R ⊗[k] M.X) ≃ₗ[k] ((free k R) ⊗ M).X :=
  (asIso (BimoduleCenter.front (free k R) (insert k R) M)).toLinearEquiv

theorem front_tmul (a : R) (m : M.X) :
    front M (a ⊗ₜ[k] m) = pair (free k R) M (a ⊗ₜ[k] (1 : R)) m := rfl

/-- Extend the choice of an image of 1 ⊗ 1. -/
def onGenerator (m : M.X) : free k R ⟶ M := by
  let r := (LinearMap.applyₗ (R := k) m).comp (right M)
  let f : (free k R).X →ₗ[k] M.X :=
    TensorProduct.lift (((LinearMap.llcomp k R M.X M.X).flip r).comp (left M))
  have e (a b : R) : f (a ⊗ₜ[k] b) = left M a (right M b m) := rfl
  apply ofLinear f
  · intro a t
    change R ⊗[k] R at t
    induction t using TensorProduct.inductionOn with
    | tmul b c => rw [free_left, e, e, left_mul]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  · intro a t
    change R ⊗[k] R at t
    induction t using TensorProduct.inductionOn with
    | tmul b c => rw [free_right, e, e, right_mul, middle]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem onGenerator_tmul (m : M.X) (a b : R) :
    underlying (onGenerator M m) (a ⊗ₜ[k] b) = left M a (right M b m) := rfl

@[simp] theorem onGenerator_apply (m : M.X) :
    underlying (onGenerator M m) (generator k R) = m := by
  rw [generator, onGenerator_tmul, left_one, right_one]

theorem free_ext {f g : free k R ⟶ M}
    (p : underlying f (generator k R) = underlying g (generator k R)) : f = g := by
  apply Bimod.hom_ext
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun a b => ?_
  have e : left (free k R) a (right (free k R) b (generator k R)) = a ⊗ₜ[k] b := by
    rw [generator, free_right, free_left, mul_one, one_mul]
  change underlying f (a ⊗ₜ[k] b) = underlying g (a ⊗ₜ[k] b)
  rw [← e, map_left, map_right, p, map_left, map_right]

/-- Evaluation at 1 ⊗ 1 represents the underlying module. -/
def freeHom : (free k R ⟶ M) ≃ₗ[k] M.X where
  toFun f := underlying f (generator k R)
  invFun := onGenerator M
  left_inv _ := free_ext M (onGenerator_apply _ _)
  right_inv := onGenerator_apply M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end CatLib.BimodulePowers
