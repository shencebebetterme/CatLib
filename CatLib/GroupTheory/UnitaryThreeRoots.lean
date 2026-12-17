/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:25:45 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.LinearCombination

/-! # The two opposite unipotent subgroups of SU₃

The Hermitian form pairs the first and third coordinates and has norm
one on the middle coordinate. The two root groups are written inside
SL₃, so their multiplication and the Bruhat identities can be used before
any choice of orthonormal basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Three

open Matrix Subgroup
open scoped Matrix MatrixGroups

variable {F : Type*} [Field F] [StarRing F]

/-- Condition for a unipotent matrix to preserve the Hermitian form. -/
def Root (x y : F) : Prop := star y + y + star x * x = 0

theorem Root.mul {x y z t : F} (a : Root x y) (b : Root z t) :
    Root (x+z) (y+t-star x*z) := by
  unfold Root at *
  simp only [star_add,star_sub,star_mul,star_star]
  linear_combination a + b

theorem Root.inv {x y : F} (h : Root x y) : Root (-x) (star y) := by
  unfold Root at *
  rw [star_star,star_neg,neg_mul_neg,add_comm y]
  exact h

theorem Root.ne {x y : F} (h : Root x y) (ne : x ≠ 0) : y ≠ 0 := by
  rintro rfl
  simp [Root,ne] at h

def upper (x y : F) : SL(3,F) :=
  ⟨!![1,-star x,y; 0,1,x; 0,0,1], by simp [det_fin_three]⟩

def lower (x y : F) : SL(3,F) :=
  ⟨!![1,0,0; -x,1,0; y,star x,1], by simp [det_fin_three]⟩

def swap (F : Type*) [Field F] : SL(3,F) :=
  ⟨!![0,0,1; 0,-1,0; 1,0,0], by simp [det_fin_three]⟩

theorem swap_sq (F : Type*) [Field F] : swap F * swap F = 1 := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul]
  simp [swap,one_fin_three]

theorem swap_upper (x y : F) : swap F * upper x y * swap F = lower x y := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul]
  simp [swap,upper,lower]

theorem upper_zero : upper (0 : F) 0 = 1 := by
  apply Subtype.ext
  simp [upper,one_fin_three]

theorem upper_injective {x y z t : F} (h : upper x y = upper z t) : x = z ∧ y = t :=
  ⟨congrArg (fun a : SL(3,F) => a.val 1 2) h,
    congrArg (fun a : SL(3,F) => a.val 0 2) h⟩

theorem upper_mul (x y z t : F) :
    upper x y * upper z t = upper (x+z) (y+t-star x*z) := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul]
  simp [upper,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

theorem upper_inv {x y : F} (h : Root x y) : (upper x y)⁻¹ = upper (-x) (star y) := by
  apply inv_eq_of_mul_eq_one_right
  rw [upper_mul,add_neg_cancel,mul_neg,sub_neg_eq_add,add_comm y,h,upper_zero]

theorem lower_mul (x y z t : F) :
    lower x y * lower z t = lower (x+z) (y+t-star x*z) := by
  simp only [← swap_upper]
  simp only [← mul_assoc, ← upper_mul]
  rw [mul_assoc _ (swap F) (swap F), swap_sq, mul_one]

theorem lower_inv {x y : F} (h : Root x y) : (lower x y)⁻¹ = lower (-x) (star y) := by
  apply inv_eq_of_mul_eq_one_right
  rw [lower_mul,add_neg_cancel,mul_neg,sub_neg_eq_add,add_comm y,h]
  rw [← swap_upper,upper_zero,mul_one,swap_sq]

/-- The order-q³ unipotent subgroup. -/
def unipotent (F : Type*) [Field F] [StarRing F] : Subgroup SL(3,F) where
  carrier := {g | ∃ x y : F, Root x y ∧ g = upper x y}
  one_mem' := ⟨0,0,by simp [Root],upper_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨x,y,h,rfl⟩ ⟨z,t,k,rfl⟩
    exact ⟨_,_,h.mul k,upper_mul x y z t⟩
  inv_mem' := by
    rintro _ ⟨x,y,h,rfl⟩
    exact ⟨_,_,h.inv,upper_inv h⟩

end CatLib.Unitary.Three
