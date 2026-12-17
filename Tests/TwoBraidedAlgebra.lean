/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:12:44 +08:00
-/
import CatLib.TwoCategory.TwoVect.BraidedAlgebra.Basic
import CatLib.Models.Fibonacci.Fusion
import CatLib.Models.Ising.Fusion
import CatLib.Models.SuperVectorSpaces

/-! Opposite and braided algebras in 2Vect. -/

noncomputable section
open CategoryTheory CatLib CatLib.TwoCategory TwoVect

namespace TwoBraidedAlgebraTests
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] (A : AlgebraObject k)

example : AlgebraObject.Comparison A.opposite.opposite A := A.doubleOpposite

example : A.Braiding ≃ BraidedCategory A.toMonoidal.base.carrier := A.braidingEquiv

example (b : A.Braiding) : A.braidingEquiv.symm (A.braidingEquiv b) = b :=
  A.braidingEquiv.symm_apply_apply b

def fib := AlgebraObject.ofMultifusion ℂ Fibonacci.Category
def ising := AlgebraObject.ofMultifusion ℂ Ising.Category
def super := AlgebraObject.ofMultifusion ℂ (SVec ℂ)

def fibBraiding : fib.Braiding :=
  AlgebraObject.ofMultifusionBraiding ℂ Fibonacci.Category

def isingBraiding : ising.Braiding :=
  AlgebraObject.ofMultifusionBraiding ℂ Ising.Category

def superBraiding : super.Braiding :=
  AlgebraObject.ofMultifusionBraiding ℂ (SVec ℂ)

example : fib.algebra.mul ≅ fib.opposite.algebra.mul := fibBraiding.1

end TwoBraidedAlgebraTests

#print axioms LinearMonoidal.reverse_reverse
#print axioms AlgebraObject.opposite
#print axioms AlgebraObject.oppositeMulIso
#print axioms AlgebraObject.oppositeUnitIso
#print axioms AlgebraObject.doubleOpposite
#print axioms AlgebraObject.Comparison.opposite
#print axioms AlgebraObject.crossingEquiv
#print axioms AlgebraObject.braidingEquiv
#print axioms LinearMonoidal.braiding_iff
#print axioms TwoBraidedAlgebraTests.fibBraiding
#print axioms TwoBraidedAlgebraTests.isingBraiding
#print axioms TwoBraidedAlgebraTests.superBraiding
