/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:10:19 +08:00
-/
module

public import CatLib.HopfAlgebra.Super.Coproduct
public import CatLib.HopfAlgebra.Super.Homogeneous

/-! # Multiplication of functions in the super coordinate algebra

A homogeneous function of degree i translates the second operand by
the i-th power of the left translation. Both translations preserve
parity, so this is an associative graded multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.ParityCharacter
open Coalgebra HopfAlgebra Super TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (z : ParityCharacter k H)
local notation "ε" => counit (R := k) (A := H)
local notation "L" => z.left.toLinearMap
local notation "R" => z.right.toLinearMap
local notation "T" => z.parity.toLinearMap

theorem parity_left (x : H) : z.parity (z.left x) = z.left (z.parity x) := by
  rw [parity_apply,commute,parity_apply]

theorem parity_right (x : H) : z.parity (z.right x) = z.right (z.parity x) := by
  rw [parity_apply,parity_apply,commute]

theorem degree_mul {a b : H} {i j : Bool}
    (ha : HasDegree (T) i a) (hb : HasDegree (T) j b) :
    HasDegree (T) (i ^^ j) (a * b) := by
  change z.parity (a * b) = _
  rw [map_mul, show z.parity a = _ from ha,show z.parity b = _ from hb]
  cases i <;> cases j <;> simp [BoolSign.oriented]

theorem degree_left {x : H} {j : Bool} (h : HasDegree (T) j x) (i : Bool) :
    HasDegree (T) j (power (L) i x) := by
  cases i
  · exact h
  · change z.parity (z.left x) = _
    rw [parity_left,show z.parity x = _ from h]
    exact sign_map (L) j x

theorem power_left_mul (i : Bool) (a b : H) :
    power (L) i (a*b) = power (L) i a * power (L) i b := by
  cases i
  · rfl
  · exact map_mul z.left a b

theorem power_left_add (i j : Bool) (x : H) :
    power (L) i (power (L) j x) = power (L) (i ^^ j) x := power_add z.left_left i j x

variable [NeZero (2 : k)]

def superMul : H →ₗ[k] H →ₗ[k] H := twist (T) (L) (LinearMap.mul k H)

local infixl:70 " ⋆ " => z.superMul

theorem superMul_of_degree {x : H} {i : Bool} (h : HasDegree (T) i x) (y : H) :
    x ⋆ y = x * power (L) i y := twist_apply h _ _ y

theorem degree_superMul {x y : H} {i j : Bool} (h : HasDegree (T) i x) (l : HasDegree (T) j y) :
    HasDegree (T) (i ^^ j) (x ⋆ y) := by
  rw [superMul_of_degree z h]
  exact z.degree_mul h (z.degree_left l i)

theorem one_superMul (x : H) : (1:H) ⋆ x = x := by
  have h : HasDegree (T) false 1 := map_one z.parity
  rw [superMul_of_degree z h,one_mul]
  rfl

theorem superMul_one (x : H) : x ⋆ 1 = x := by
  induction x using degree_induction (p := T) z.parity_parity with
  | add x y i j => rw [map_add,LinearMap.add_apply,i,j]
  | homogeneous i a h =>
    rw [superMul_of_degree z h]
    cases i <;> simp [power]

theorem superMul_assoc (x y w : H) : (x ⋆ y) ⋆ w = x ⋆ (y ⋆ w) := by
  induction x using degree_induction (p := T) z.parity_parity with
  | add a b i j => simp only [map_add,LinearMap.add_apply,i,j]
  | homogeneous i a h =>
    induction y using degree_induction (p := T) z.parity_parity with
    | add b c l m => simp only [map_add,LinearMap.add_apply,l,m]
    | homogeneous j b l =>
      rw [superMul_of_degree z (z.degree_superMul h l),superMul_of_degree z h,
        superMul_of_degree z h,superMul_of_degree z l,power_left_mul,power_left_add,mul_assoc]

theorem parity_superMul (x y : H) : z.parity (x ⋆ y) = z.parity x ⋆ z.parity y := by
  induction x using degree_induction (p := T) z.parity_parity with
  | add a b i j => simp only [map_add,LinearMap.add_apply,i,j]
  | homogeneous i a h =>
    rw [show z.parity a = _ from h,superMul_of_degree z h,map_mul,
      show z.parity a = _ from h]
    cases i <;> simp [BoolSign.oriented,power,superMul_of_degree z h,parity_left]

theorem vanishes_odd (f : H →ₐ[k] k) (e : ∀ a, f (z.parity a) = f a)
    {x : H} (hx : HasDegree (T) true x) : f x = 0 := by
  have w := e x
  rw [show z.parity x = -x from hx,map_neg] at w
  exact (mul_eq_zero.mp (show (2:k) * f x = 0 by
    rw [two_mul]; exact (congrArg (· + f x) w.symm).trans (neg_add_cancel _))).resolve_left (NeZero.ne _)

theorem superMul_character (f : H →ₐ[k] k) (e : ∀ a, f (z.parity a) = f a)
    (x y : H) : f (x ⋆ y) = f x * f y := by
  induction x using degree_induction (p := T) z.parity_parity with
  | add a b i j => simp only [map_add,LinearMap.add_apply,i,j,add_mul]
  | homogeneous i a h =>
    rw [superMul_of_degree z h,map_mul]
    cases i
    · rfl
    · rw [z.vanishes_odd f e h,zero_mul,zero_mul]

theorem counit_superMul (x y : H) : (ε) (x ⋆ y) = (ε) x * (ε) y :=
  z.superMul_character (Bialgebra.counitAlgHom k H) z.counit_parity x y

theorem point_superMul (x y : H) : z.point (x ⋆ y) = z.point x * z.point y :=
  z.superMul_character z.point z.point_parity x y

end CatLib.ParityCharacter
