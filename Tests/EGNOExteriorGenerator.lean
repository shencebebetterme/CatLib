/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:32:16 +08:00
-/
import CatLib.HopfAlgebra.ComoduleTensor.FiniteDeligne
import CatLib.CategoryTheory.Abelian.DeligneSquare

open CategoryTheory CatLib FiniteRightComodule
open scoped TensorProduct

universe u
variable {k A B : Type u} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B] [FiniteDimensional k A] [FiniteDimensional k B]

example : Projective (exterior (dualRegular k A) (dualRegular k B)) :=
  ((dualRegular_one k A).tensor (dualRegular_one k B)).projective

example : IsSeparator (exterior (dualRegular k A) (dualRegular k B)) :=
  ((dualRegular_one k A).tensor (dualRegular_one k B)).isSeparator

example (X : FiniteRightComodule k A) (Y : FiniteRightComodule k B) :
    Function.Bijective ((exteriorBilinear k A B).mapTensor (dualRegular k A) X (dualRegular k B) Y) :=
  (dualRegular_one k A).mapTensor_bijective (dualRegular_one k B) X Y

noncomputable example : DeligneTensorProduct.{u,u+1} k (FiniteRightComodule k A)
    (FiniteRightComodule k B) (FiniteRightComodule k (A ⊗[k] B)) :=
  finiteDeligne k A B

#print axioms DeligneTensorProduct.ofEquivalences
#print axioms DeligneTensorProduct.ofSquare
#print axioms FiniteRightComodule.finiteDeligne
#print axioms FiniteRightComodule.exteriorBilinear
#print axioms FiniteRightComodule.exterior_exact_left
#print axioms FiniteRightComodule.exterior_exact_right
#print axioms FiniteRightComodule.IsRegularGenerator.evalEquiv
#print axioms FiniteRightComodule.IsRegularGenerator.isSeparator
#print axioms FiniteRightComodule.IsRegularGenerator.projective
#print axioms FiniteRightComodule.IsRegularGenerator.tensor
#print axioms FiniteRightComodule.IsRegularGenerator.mapTensor_bijective
