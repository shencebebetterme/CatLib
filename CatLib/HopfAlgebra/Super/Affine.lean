/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:14:37 +08:00
-/
module

public import CatLib.HopfAlgebra.Super.Antipode
public import CatLib.HopfAlgebra.FiniteComodule

/-! # Affine supergroups with a distinguished parity point

Work in coordinates on a vector space H. An involution is equivalent
to a ℤ/2-grading over a field of characteristic different from two.
The coalgebra is an ordinary Mathlib coalgebra. Multiplication is an
explicit bilinear map, so it can coexist with the ordinary multiplication
of the reconstructed Hopf algebra on the same vector space.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Coalgebra WithConv Super Module TensorProduct
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [NeZero (2 : k)] [AddCommGroup H] [Module k H]
    [Coalgebra k H]

/-- A Hopf algebra object in super vector spaces, in homogeneous
coordinates. Multiplication is unital, associative and even. -/
structure HopfSuperalgebra where
  parity : Module.End k H
  involutive : ∀ x, parity (parity x) = x
  unit : H
  mul : H →ₗ[k] H →ₗ[k] H
  one_mul : ∀ x, mul unit x = x
  mul_one : ∀ x, mul x unit = x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  parity_one : parity unit = unit
  parity_mul : ∀ x y, parity (mul x y) = mul (parity x) (parity y)
  counit_parity : ∀ x, counit (R := k) (parity x) = counit x
  comul_parity : ∀ x, comul (R := k) (parity x) = TensorProduct.map parity parity (comul x)
  counit_one : counit (R := k) unit = 1
  comul_one : comul (R := k) unit = unit ⊗ₜ[k] unit
  counit_mul : ∀ x y, counit (R := k) (mul x y) = counit x * counit y
  comul_mul : ∀ x y, comul (R := k) (mul x y) =
    tensorMul parity mul (comul x) (comul y)
  antipode : Module.End k H
  parity_antipode : ∀ x, antipode (parity x) = parity (antipode x)
  left_inv : ∀ x, TensorProduct.lift mul (antipode.rTensor H (comul x)) =
    counit (R := k) x • unit
  right_inv : ∀ x, TensorProduct.lift mul (antipode.lTensor H (comul x)) =
    counit (R := k) x • unit

/-- An affine supergroup specified by its supercommutative coordinate
Hopf superalgebra, as in EGNO 9.11.11. -/
structure AffineSupergroup extends HopfSuperalgebra k H where
  supercomm : ∀ i j x y, HasDegree parity i x → HasDegree parity j y →
    mul x y = BoolSign.oriented (i && j) (mul y x)

local notation "D" => WithConv (Dual k H)

/-- A k-point z of square one. Conjugation by z induces the given
parity involution on functions. -/
structure AffineSupergroup.ParityPoint (G : AffineSupergroup k H) where
  eval : H →ₗ[k] k
  eval_one : eval G.unit = 1
  eval_mul : ∀ a b, eval (G.mul a b) = eval a * eval b
  even : ∀ a, eval (G.parity a) = eval a
  square : toConv eval * toConv eval = 1
  adjoint : ∀ (f : D) (x : H), f.ofConv (G.parity x) =
    (toConv eval * f * toConv eval).ofConv x

namespace ParityCharacter

variable {K A : Type*} [Field K] [Ring A] [HopfAlgebra K A] [NeZero (2 : K)]
    (z : ParityCharacter K A)

/-- Dual form of the modification in AEG, Theorem 3.1.1.
No finite-dimensionality assumption is required. -/
def superalgebra : HopfSuperalgebra K A where
  parity := z.parity.toLinearMap
  involutive := z.parity_parity
  unit := 1
  mul := z.superMul
  one_mul := z.one_superMul
  mul_one := z.superMul_one
  assoc := z.superMul_assoc
  parity_one := map_one z.parity
  parity_mul := z.parity_superMul
  counit_parity := z.counit_parity
  comul_parity := z.comul_parity
  counit_one := Bialgebra.counit_one
  comul_one := Bialgebra.comul_one
  counit_mul := z.counit_superMul
  comul_mul := z.comul_superMul
  antipode := z.superAntipode
  parity_antipode := z.superAntipode_parity
  left_inv x := by rw [z.superAntipode_left,Algebra.algebraMap_eq_smul_one]
  right_inv x := by rw [z.superAntipode_right,Algebra.algebraMap_eq_smul_one]

def Supercommutative : Prop := ∀ (i j : Bool) (x y : A),
  HasDegree z.parity.toLinearMap i x → HasDegree z.parity.toLinearMap j y →
    z.superMul x y = BoolSign.oriented (i && j) (z.superMul y x)

def group (h : z.Supercommutative) : AffineSupergroup K A := ⟨z.superalgebra,h⟩

def parityPoint (h : z.Supercommutative) : AffineSupergroup.ParityPoint K A (z.group h) where
  eval := z.point.toLinearMap
  eval_one := map_one z.point
  eval_mul := z.point_superMul
  even := z.point_parity
  square := z.square
  adjoint f x := by
    change f.ofConv (z.parity x) = _
    rw [parity_apply,dual_left,dual_right]

end ParityCharacter
end CatLib
