/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:49:16 +08:00
-/
import CatLib.CategoryTheory.Abelian.DeligneGenerator
import CatLib.TensorCategory.Basic

open CategoryTheory CatLib

#check DeligneTensorProduct.dualHomProbe
#check DeligneTensorProduct.isZero_of_hom_from_exterior
#check DeligneTensorProduct.isZero_of_hom_from_generators
#check DeligneTensorProduct.isSeparator
#check DeligneTensorProduct.projective_identity_sum

universe u v w l
variable {k : Type l} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [FiniteTensorCategory k C] [FiniteTensorCategory k E]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C C E) (G : C) [Projective G] (s : IsSeparator G)

example : GeneratorPairing.GeneratesProjectives (T.tensor.obj.obj (G, G)) :=
  fun P _ => T.projective_identity_sum G G s s P

#print axioms DeligneTensorProduct.isZero_of_hom_from_exterior
#print axioms DeligneTensorProduct.isSeparator
#print axioms DeligneTensorProduct.projective_identity_sum
