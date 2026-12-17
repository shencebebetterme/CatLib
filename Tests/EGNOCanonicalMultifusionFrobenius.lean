/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:59:06 +08:00
-/
import CatLib.TensorCategory.Module.CanonicalMultifusionFrobenius

open CatLib CategoryTheory
open MonoidalCategory MonoidalLeftAction MonObj

#print axioms BlockMorita.columnEvaluationFullyFaithful
#print axioms BlockMorita.columnFunctors_semisimple
#print axioms BlockMorita.columnDualFusion
#print axioms BlockMorita.columnEnd_projective
#print axioms BlockMorita.exists_visible_column
#print axioms DualModuleCategory.splitEpi_of_column
#print axioms DualModuleCategory.endofunctors_semisimple_of_multifusion
#print axioms DeligneTensorProduct.target_semisimple
#print axioms CanonicalAlgebra.bimodule_projective
#print axioms CanonicalAlgebra.enveloping_separable
#print axioms CanonicalAlgebra.enveloping_normalized_frobenius

universe u v w l
variable {k : Type l} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [MultifusionCategory k C] [FiniteMultitensorCategory k E]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C C E)
  (e : T.tensor.obj ⋙ actionRight E (𝟙_ C) ≅ tensor C)
  (unit : 𝟙_ E ≅ T.tensor.obj.obj (𝟙_ C, 𝟙_ C))
  (m : T.tensor.obj.prod T.tensor.obj ⋙ tensor E ≅ HopfBimodule.envelopingProduct C ⋙ T.tensor.obj)

local notation "A" => HopfBimodule.envelopingAlgebra T e m

include unit in
example : ∃ d : ComonObj (A).X, @IsFrobeniusAlgebraObject E _ _ (A).X _ d ∧
    IsIso (d.comul ≫ μ[(A).X]) :=
  CanonicalAlgebra.enveloping_normalized_frobenius T e unit m
