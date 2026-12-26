/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.RingTheory.ZPlusRing
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section
/-! # Frobenius–Perron dimensions in a `ℤ₊`-ring -/

open Module
open scoped TensorProduct

variable {ι A : Type*} [Ring A]

/-- A ring with basis `b` is **transitive** when for all basis elements `X`, `Z` there are
basis elements `Y₁`, `Y₂` such that `Z` has a non-zero coefficient in `X * Y₁` and in
`Y₂ * X`.

See more: egno-tensor-categories p.70
See more: egno-tensor-categories p.69
See more: egno-tensor-categories p.70 -/
def IsTransitiveZPlusRing (b : Basis ι ℤ A) : Prop :=
  ∀ x z : ι, (∃ y, b.repr (b x * b y) z ≠ 0) ∧ ∃ y, b.repr (b y * b x) z ≠ 0

namespace ZPlusRingB

/-- The number `λ(N_x)`: the largest non-negative real eigenvalue of left multiplication by
`x`, read as an endomorphism of the real vector space `ℝ ⊗ A`.  In a basis of `A` this
endomorphism is given by the integer matrix `N_x` of left multiplication by `x`.

It is defined as the supremum of the set of non-negative eigenvalues, so it is `0` when that
set is empty or unbounded.  When `N_x` is a square matrix with non-negative entries the
Frobenius–Perron theorem says that the set has a largest element.

This is the eigenvalue step in the definition of the Frobenius–Perron dimension, of a
`ℤ₊`-ring (`ZPlusRingB.FPdim`) and of an object of a tensor category (`CatLib.TensorCategory.FPdim`). -/
noncomputable def perronEigenvalue (x : A) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r}

/-- The **Frobenius–Perron dimension** of a ring `A` with `ℤ`-basis `b`: the additive map
`A → ℝ` whose value on a basis element `X` is `perronEigenvalue X`, the largest non-negative
eigenvalue of the matrix of left multiplication by `X`.

The source defines it for transitive unital `ℤ₊`-rings of finite rank, where the
Frobenius–Perron theorem provides the eigenvalue.  Here it is defined for every ring with a
`ℤ`-basis; a basis element whose left multiplication has no non-negative eigenvalue, or
unboundedly large ones, gets the value `0`.

Convention: the values are real numbers, the source's map to `ℂ` being this one followed by `ℝ → ℂ`; it is defined for every ring with a `ℤ`-basis, and a basis element whose left multiplication has no non-negative eigenvalue, or unboundedly large ones, has the value `0`.

See more: egno-tensor-categories p.70
See more: egno-tensor-categories p.70 -/
noncomputable def FPdim (b : Basis ι ℤ A) : A →+ ℝ :=
  (b.constr ℤ fun i => perronEigenvalue (b i)).toAddMonoidHom

end ZPlusRingB
