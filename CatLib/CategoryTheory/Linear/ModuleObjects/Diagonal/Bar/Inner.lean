/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:21:32 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Legs


/-! # Conjugation by algebra units and transport along algebra maps
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H

variable (k) {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]

/-- Inner automorphism with the unit on the left. -/
def innerAut (a : Aˣ) : A ≃ₐ[k] A where
  toFun x := a.val * x * a.inv
  invFun x := a.inv * x * a.val
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_add' x y := by rw [mul_add, add_mul]
  map_mul' x y := by simp [mul_assoc]
  commutes' r := by rw [← Algebra.commutes, mul_assoc, a.val_inv, mul_one]

/-- Conjugation respects the order of multiplication. -/
def conjugation (A : Type*) [Ring A] [Algebra k A] : Aˣ →* (A ≃ₐ[k] A) where
  toFun := innerAut k
  map_one' := AlgEquiv.ext fun x => by
    change (1 : A) * x * 1 = x
    rw [one_mul, mul_one]
  map_mul' a b := AlgEquiv.ext fun x => by
    change (a.val * b.val) * x * (b.inv * a.inv) = a.val * (b.val * x * b.inv) * a.inv
    simp only [mul_assoc]

variable {k}

theorem inner_apply (a : Aˣ) (x : A) : innerAut k a x = a.val * x * a.inv := rfl

theorem inner_comp (a b : Aˣ) (x : A) : innerAut k a (innerAut k b x) = innerAut k (a*b) x :=
  congrArg (fun f : A ≃ₐ[k] A => f x) (map_mul (conjugation k A) a b).symm

theorem inner_fixed (a : Aˣ) (x : A) : innerAut k a x = x ↔ Commute a.val x := by
  rw [inner_apply]
  exact ⟨fun h => show a.val * x = x * a.val from by
    simpa only [mul_assoc, a.inv_val, mul_one] using congrArg (· * a.val) h,
    fun h => by rw [h.eq, mul_assoc, a.val_inv, mul_one]⟩

theorem map_inner (f : A →ₐ[k] B) (a : Aˣ) (x : A) :
    f (innerAut k a x) = innerAut k (Units.map f.toMonoidHom a) (f x) := by
  rw [inner_apply, map_mul, map_mul]
  rfl

end CatLib.ModuleObjects.Diagonal.Bar
