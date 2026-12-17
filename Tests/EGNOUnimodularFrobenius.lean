/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:59:54 +08:00
-/
import CatLib.TensorCategory.Module.UnimodularFrobenius

open CategoryTheory MonoidalCategory MonoidalLeftAction CatLib
open scoped MonoidalLeftAction
noncomputable section

universe u v w l
variable {k : Type l} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k E] [MonoidalLeftAction E C]
  [LinearModuleCategory E C k] (T : DeligneTensorProduct.{v,max (v+1) l} k C C E)
  (e : T.tensor.obj ⋙ actionRight E (𝟙_ C) ≅ tensor C)
  (m : T.tensor.obj.prod T.tensor.obj ⋙ tensor E ≅ HopfBimodule.envelopingProduct C ⋙ T.tensor.obj)
  (u : 𝟙_ E ≅ T.tensor.obj.obj (𝟙_ C, 𝟙_ C)) (h : IsUnimodularMultitensorCategory k C)

-- Neither category is required to have simple unit. Exactness of the action,
-- existence of the internal Hom and the self-duality (7.66) are all derived.
example : ∃ c : ComonObj (HopfBimodule.envelopingAlgebra T e m).X,
    @IsFrobeniusAlgebraObject E _ _ (HopfBimodule.envelopingAlgebra T e m).X _ c :=
  HopfBimodule.envelopingAlgebra_frobenius T e u h m

example : IsUnimodularMultitensorCategory k E := T.isUnimodular u h

#print axioms CatLib.isUnimodularMultitensorCategory_iff
#print axioms HopfBimodule.exteriorActionIso
#print axioms HopfBimodule.envelopingExactAction
#print axioms DeligneTensorProduct.isUnimodular
#print axioms HopfBimodule.unimodularRegularIso
#print axioms HopfBimodule.envelopingAlgebra_frobenius
