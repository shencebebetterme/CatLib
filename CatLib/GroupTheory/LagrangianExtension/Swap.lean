/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:23:12 +08:00
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Cyclic Tate cohomology in degree one for the permutation module -/
@[expose] public section
noncomputable section
namespace CatLib.SwapCohomology
open scoped TensorProduct
open TensorProduct
universe u
variable {B D E : Type*} [AddCommGroup B] [AddCommGroup D] [AddCommGroup E]

abbrev Square (B : Type u) [AddCommGroup B] := B ⊗[ℤ] B
abbrev flip (B : Type u) [AddCommGroup B] := TensorProduct.comm ℤ B B

def skew (B : Type u) [AddCommGroup B] : AddSubgroup (Square B) where
  carrier := {t | flip B t = -t}
  zero_mem' := by simp
  add_mem' {x y} h k := by
    change flip B (x+y) = -(x+y)
    rw [map_add,show flip B x = -x from h,show flip B y = -y from k,neg_add]
  neg_mem' {x} h := by
    change flip B (-x) = -(-x)
    rw [map_neg,show flip B x = -x from h]

def boundary (B : Type u) [AddCommGroup B] : Square B →+ skew B where
  toFun t := ⟨t - flip B t, by
    change flip B (t - flip B t) = -(t - flip B t)
    simp [flip]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp; abel)

/-- The explicit quotient in Example B.1.3. -/
abbrev H (B : Type u) [AddCommGroup B] := skew B ⧸ (boundary B).range

def squareMap (f : B →+ D) := TensorProduct.map f.toIntLinearMap f.toIntLinearMap

@[simp] theorem squareMap_tmul (f : B →+ D) (x y : B) :
    squareMap f (x ⊗ₜ[ℤ] y) = f x ⊗ₜ[ℤ] f y := rfl

theorem commute (f : B →+ D) (t : Square B) :
    flip D (squareMap f t) = squareMap f (flip B t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [flip]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

def skewMap (f : B →+ D) : skew B →+ skew D where
  toFun x := ⟨squareMap f x.val,by
    change flip D _ = -_
    rw [commute,show flip B x.val = -x.val from x.property,map_neg]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def induced (f : B →+ D) : H B →+ H D :=
  QuotientAddGroup.map _ _ (skewMap f) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨squareMap f x,Subtype.ext (show _ - flip D _ = squareMap f (x - flip B x) by
      rw [map_sub,commute])⟩)

def torsion (B : Type u) [AddCommGroup B] : AddSubgroup B where
  carrier := {x | x+x=0}
  zero_mem' := zero_add _
  add_mem' {x y} h k := by
    change x+y+(x+y)=0
    rw [add_add_add_comm,show x+x=0 from h,show y+y=0 from k,add_zero]
  neg_mem' {x} h := by
    change -x + -x = 0
    rw [← neg_add,show x+x=0 from h,neg_zero]

def diagonal (x : torsion B) : skew B :=
  ⟨x.val ⊗ₜ[ℤ] x.val,by
    change flip B _ = -_
    simp only [flip,comm_tmul]
    exact eq_neg_of_add_eq_zero_left (by
      rw [← add_tmul,show x.val+x.val=0 from x.property,zero_tmul])⟩

end CatLib.SwapCohomology