/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:40:48 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.DescendQuotient

/-! # Algebra comparisons for quasi-Hopf structures

The map sends a basis to a basis and need not be injective. In particular
the construction can be used with a specialization at an arbitrary point.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.Quasi
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {R k ι κ : Type*} [CommRing R] [Field k] [Algebra R k]
    {A H B D : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    [Ring H] [Algebra k H] [Algebra R H] [IsScalarTower R k H]
    [Ring D] [Algebra k D] [Algebra R D] [IsScalarTower R k D]

/-- Multiplication and unit compatible with a change of coefficients. -/
structure Comparison (R k ι A H : Type*) [CommRing R] [Field k] [Algebra R k]
    [Ring A] [Algebra R A] [Ring H] [Algebra k H] [Algebra R H]
    extends BasisModel R k ι A H where
  one : incl 1 = 1
  mul : ∀ x y, incl (x*y) = incl x * incl y

namespace Comparison

variable (m : Comparison R k ι A H) (p : Comparison R k κ B D)

def tensor : Comparison R k (ι × κ) (A ⊗[R] B) (H ⊗[k] D) where
  toBasisModel := m.toBasisModel.tensor p.toBasisModel
  one := by
    rw [Algebra.TensorProduct.one_def,Algebra.TensorProduct.one_def,
      BasisModel.tensor_incl_tmul,m.one,p.one]
  mul x y := by
    induction x with
    | add _ _ hx hy => simp only [add_mul,map_add,hx,hy]
    | tmul x v =>
      induction y with
      | add _ _ hx hy => simp only [mul_add,map_add,hx,hy]
      | tmul y w => simp only [Algebra.TensorProduct.tmul_mul_tmul,
          BasisModel.tensor_incl_tmul,m.mul,p.mul]

theorem tmul (a : A) (b : B) :
    (m.tensor p).incl (a ⊗ₜ[R] b) = m.incl a ⊗ₜ[k] p.incl b := rfl

def scalar (R k : Type*) [CommRing R] [Field k] [Algebra R k] :
    Comparison R k Unit R k where
  toBasisModel := BasisModel.scalar R k
  one := map_one (algebraMap R k)
  mul := map_mul (algebraMap R k)

/-- The universal map for a possibly non-injective scalar extension. -/
def baseChange (k : Type*) [Field k] [Algebra R k] (b : Basis ι R A) :
    Comparison R k ι A (k ⊗[R] A) where
  source := b
  target := b.baseChange k
  incl := Algebra.TensorProduct.includeRight.toLinearMap
  basis_eq i := (Basis.baseChange_apply _ _ i).symm
  one := map_one (Algebra.TensorProduct.includeRight (R := R) (A := k) (B := A))
  mul := map_mul (Algebra.TensorProduct.includeRight (R := R) (A := k) (B := A))

end Comparison

end CatLib.ScalarDescent.Quasi
