/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:35:18 +08:00
-/
import CatLib.TwoCategory.TwoVect.ConnectedAlgebra.Identification
import CatLib.Models.Fibonacci.Fusion
import CatLib.Models.Ising.Fusion
import CatLib.Models.FiniteGroupRepresentations.Fusion
import CatLib.Models.RepS3.Category

/-! # Separable multiplications in the enveloping presentation -/
namespace TwoEnvelopingTests
open CategoryTheory MonoidalOpposite CatLib CatLib.TwoCategory CatLib.TwoCategory.TwoVect

noncomputable section
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : AlgebraObject k)
    [RigidCategory A.toMonoidal.base.carrier]

example : A.separableMultiplication.section_ ≫ A.separableMultiplication.counit = 𝟙 _ :=
  A.separableMultiplication.section_counit

def fib := Enveloping.separable ℂ Fibonacci.Category
def spin := Enveloping.separable ℂ Ising.Category
def reps := Enveloping.separable ℂ (FDRep ℂ RepS3.G)

example : fib.section_ ≫ fib.counit = 𝟙 _ := fib.section_counit
example : spin.section_ ≫ spin.counit = 𝟙 _ := spin.section_counit
example : reps.section_ ≫ reps.counit = 𝟙 _ := reps.section_counit

#print axioms DeligneTensorProduct.removeReverseEquivalence
#print axioms Enveloping.pureIso
#print axioms Enveloping.essSurj
#print axioms Enveloping.separable
#print axioms Enveloping.identify
#print axioms Enveloping.ofMultifusionIso
#print axioms AlgebraObject.envelopingIso
#print axioms AlgebraObject.separableMultiplication
#print axioms fib
#print axioms spin
#print axioms reps
end
end TwoEnvelopingTests
