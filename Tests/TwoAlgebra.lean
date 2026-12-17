/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:03:09 +08:00
-/
import CatLib.TwoCategory.TwoVect.Algebra
import CatLib.Models.Fibonacci.Fusion
import CatLib.Models.Ising.Fusion
import CatLib.Models.FiniteGroupRepresentations.Fusion
import CatLib.Models.RepS3.Category
import CatLib.Models.SuperVectorSpaces

/-! Examples for the comparison between 2Vect algebras and linear
monoidal categories, including fusion products of simple objects. -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib CatLib.TwoCategory CatLib.TwoCategory.TwoVect

namespace TwoAlgebraTests
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]

example (A : AlgebraObject k) :
    AlgebraObject.Comparison A.toMonoidal.toAlgebra A := A.roundTrip

example (M : LinearMonoidal k) :
    LinearMonoidal.Comparison M.toAlgebra.toMonoidal M := M.roundTrip

example (A B : AlgebraObject k) (F : AlgebraObject.Map A B) :
    AlgebraObject.Map.lift F.pure = F := F.lift_pure

example (A B : AlgebraObject k) :
    AlgebraObject.Map A B ≌ LinearMonoidal.Map A.toMonoidal B.toMonoidal :=
  AlgebraObject.Map.homEquivalence A B

def fib := AlgebraObject.ofMultifusion ℂ Fibonacci.Category
def ising := AlgebraObject.ofMultifusion ℂ Ising.Category
def reps := AlgebraObject.ofMultifusion ℂ (FDRep ℂ RepS3.G)
def super := AlgebraObject.ofMultifusion ℂ (SVec ℂ)
def vectors := AlgebraObject.ofMultifusion ℂ (FGModuleCat ℂ)

example : AlgebraObject.rigidClass (Quotient.mk _ fib) :=
  ⟨AlgebraObject.ofMultifusionRigid ℂ Fibonacci.Category⟩

example : ising.toMonoidal.AdmitsMultifusion :=
  ising.toMonoidal.admitsMultifusion_iff.mpr
    ⟨AlgebraObject.ofMultifusionRigid ℂ Ising.Category⟩

open Fibonacci in
def fibSquare :
    fib.algebra.mul.obj.obj
      ((deligne fib.base fib.base).tensor.obj.obj (tauLine, tauLine)) ≅
        ((𝟙_ Fibonacci.Category) ⊞ tauLine : Fibonacci.Category) :=
  AlgebraObject.ofMultifusionMul ℂ Fibonacci.Category tauLine tauLine ≪≫ tauTensorTau

open Ising in
def spinSquare :
    ising.algebra.mul.obj.obj
      ((deligne ising.base ising.base).tensor.obj.obj (spin, spin)) ≅
        ((𝟙_ Ising.Category) ⊞ fermion : Ising.Category) :=
  AlgebraObject.ofMultifusionMul ℂ Ising.Category spin spin ≪≫ spinTensorSpin

example : onLine reps.algebra.unit ≅ 𝟙_ (FDRep ℂ RepS3.G) :=
  AlgebraObject.ofMultifusionUnit ℂ (FDRep ℂ RepS3.G)

end TwoAlgebraTests

#print axioms TwoVect.Algebra.monoidal
#print axioms TwoVect.Algebra.linear
#print axioms TwoVect.lineEquivalence
#print axioms TwoVect.liftedMulIso
#print axioms TwoVect.ofMonoidal
#print axioms TwoVect.comparisonMonoidal
#print axioms LinearMonoidal.roundTrip
#print axioms AlgebraObject.roundTrip
#print axioms AlgebraObject.Map.equiv
#print axioms AlgebraObject.Map.homEquivalence
#print axioms algebraClassEquiv
#print axioms rigidAlgebraClassEquiv
#print axioms LinearMonoidal.isMultifusion
#print axioms AlgebraObject.ofMultifusion
#print axioms AlgebraObject.ofMultifusionRigid
#print axioms TwoAlgebraTests.fibSquare
#print axioms TwoAlgebraTests.spinSquare
