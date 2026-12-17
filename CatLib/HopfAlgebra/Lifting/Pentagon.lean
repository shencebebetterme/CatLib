/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:07:49 +08:00
-/
module

public import CatLib.HopfAlgebra.Lifting.Coassociator

/-! # The pentagon for a tentative coproduct

The two paths between the fully left and fully right parenthesized
fourfold coproduct telescope to the same difference. This is an exact
identity before reduction modulo a power of the uniformizer.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting
open Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
local notation "A₂" => A ⊗[R] A
local notation "A₃" => (A₂) ⊗[R] A
local notation "A₄" => (A₃) ⊗[R] A

/-- Insert a three-tensor valued map in the last leg of a two-tensor. -/
def insertThree (F : A →ₗ[R] A₃) : A₂ →ₗ[R] A₄ :=
  (TensorProduct.assoc R A A A).symm.toLinearMap.rTensor A ∘ₗ
    (TensorProduct.assoc R A (A₂) A).symm.toLinearMap ∘ₗ F.lTensor A

/-- Coassociativity defect, with all parentheses moved to the left. -/
def defect (d : A →ₗ[R] A₂) : A →ₗ[R] A₃ :=
  (d.rTensor A - splitLast d) ∘ₗ d

theorem defect_apply (d : A →ₗ[R] A₂) (x : A) :
    defect d x = d.rTensor A (d x) - splitLast d (d x) := rfl

/-- Applying coproducts to disjoint tensor factors commutes. -/
theorem split_disjoint (d : A →ₗ[R] A₂) (z : A₂) :
    (d.rTensor A).rTensor A (splitLast (B := A) d z) = splitLast (B := A₂) d (d.rTensor A z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx,hy]
  | tmul x y =>
    simp only [splitLast, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul]
    generalize d y = t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul a b => simp

private theorem first_defect (d : A →ₗ[R] A₂) (z : A₂) :
    (defect d).rTensor A z = (d.rTensor A).rTensor A (d.rTensor A z) - (splitLast (B := A) d).rTensor A (d.rTensor A z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul x y => simp only [LinearMap.rTensor_tmul, defect_apply, TensorProduct.sub_tmul]

private theorem last_defect (d : A →ₗ[R] A₂) (z : A₂) :
    insertThree (defect d) z = (splitLast (B := A) d).rTensor A (splitLast (B := A) d z) - splitLast (B := A₂) d (splitLast (B := A) d z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul x y =>
    simp only [insertThree, splitLast, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
      defect_apply]
    generalize d y = t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [map_add, add_sub_add_comm, TensorProduct.tmul_add]
      rw [ha, hb]
      abel
    | tmul a b =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
        TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, TensorProduct.tmul_sub, map_sub]
      generalize d a = u
      generalize d b = v
      congr 1
      induction v using TensorProduct.inductionOn with
      | add c e hc he => simp only [TensorProduct.tmul_add, map_add, hc, he]
      | tmul c e => simp

/-- The five terms of the linearized pentagon. -/
def pentagon (d : A →ₗ[R] A₂) (u : A →ₗ[R] A₃) (x : A) : A₄ :=
  insertThree u (d x) - (d.rTensor A).rTensor A (u x) +
    (splitLast (B := A) d).rTensor A (u x) - splitLast (B := A₂) d (u x) + u.rTensor A (d x)

/-- Exact cancellation around the pentagon, without any equation on d. -/
theorem pentagon_defect (d : A →ₗ[R] A₂) (x : A) : pentagon d (defect d) x = 0 := by
  rw [pentagon, first_defect, last_defect, defect_apply, map_sub, map_sub, map_sub,
    split_disjoint]
  abel

end CatLib.HopfLifting
