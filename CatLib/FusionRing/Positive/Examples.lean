/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Polynomial.Chebyshev

@[expose] public section
/-! # Examples of rings with a distinguished `ℤ`-basis -/

section BasisExt

/-! ## Checking multiplicative identities on a basis -/

open Module

namespace Module.Basis

variable {ι A : Type*} [Ring A]

/-- A linear map that reverses the products of basis elements reverses all products. -/
theorem map_mul_rev_of_basis (b : Basis ι ℤ A) (f : A →ₗ[ℤ] A)
    (h : ∀ i j, f (b i * b j) = f (b j) * f (b i)) (x y : A) : f (x * y) = f y * f x := by
  have key : (LinearMap.mul ℤ A).compr₂ f = ((LinearMap.mul ℤ A).flip.comp f).compl₂ f := by
    refine b.ext fun i => b.ext fun j => ?_
    simpa using h i j
  have := congrArg (fun F : A →ₗ[ℤ] A →ₗ[ℤ] A => F x y) key
  simpa using this

end Module.Basis

end BasisExt
