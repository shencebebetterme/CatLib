/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:20:48 +08:00
-/
import CatLib.TensorCategory.DeligneTensorLift

/-! EGNO 4.6.1. Evaluate the two natural comparisons on arbitrary pure inputs. -/

open CategoryTheory CategoryTheory.MonoidalCategory CatLib
noncomputable section
universe u v u' v' w t

variable {k : Type*} [Field k]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MultiringCategory k D]
  {A B R : Type*} [Category* A] [Category* B] [Category* R]
  [Abelian A] [Abelian B] [Abelian R] [Linear k A] [Linear k B] [Linear k R]
  {P : Type w} [Category.{t} P] [Abelian P] [Linear k P]
  (S : DeligneTensorProduct.{v,u} k C C A) (T : DeligneTensorProduct.{v',u'} k D D B)
  (U : DeligneTensorProduct.{t,w} k A B R) (V : DeligneTensorProduct k C D P)

example (X X' : C) : S.tensorLift.obj.obj (S.tensor.obj.obj (X, X')) ≅ X ⊗ X' :=
  S.tensorLiftIso.app (X, X')

example (X X' : C) (Y Y' : D) :
    (S.factorwiseMultiplication T U V).obj.obj
        (U.tensor.obj.obj (S.tensor.obj.obj (X, X'), T.tensor.obj.obj (Y, Y'))) ≅
      V.tensor.obj.obj (X ⊗ X', Y ⊗ Y') :=
  (S.multiplicationOnPairsIso T U V).app ((X, Y), (X', Y'))

#print axioms CatLib.rightExactLinear_of_iso
#print axioms CatLib.RightExactBilinearFunctor.precompose
#print axioms CatLib.DeligneTensorProduct.mapFunctors
#print axioms CatLib.DeligneTensorProduct.mapFunctorsIso
#print axioms CatLib.MultiringCategory.tensorBilinear
#print axioms CatLib.DeligneTensorProduct.tensorLift
#print axioms CatLib.DeligneTensorProduct.tensorLiftIso
#print axioms CatLib.DeligneTensorProduct.factorwiseMultiplication
#print axioms CatLib.DeligneTensorProduct.factorwiseMultiplicationIso
#print axioms CatLib.DeligneTensorProduct.multiplicationOnPairsIso
