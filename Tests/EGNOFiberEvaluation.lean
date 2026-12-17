/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:16:36 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Evaluation

/-! EGNO 5.2.1. The tensor evaluation tests use only finite-dimensional
values and left exactness on a finite linear abelian category. -/

open CategoryTheory Limits CatLib
open scoped TensorProduct

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{w} k)

example {a b : End F}
    (h : ∀ (X : C) (x : F.obj X), (a.asHom.app X).hom x = (b.asHom.app X).hom x) :
    a = b :=
  FiberEnd.ext k F h

variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C] [F.Additive] [F.Linear k]
    [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

example : FiniteDimensional k (End F) := FiberEnd.finiteDimensional k F

example {a b : End F ⊗[k] End F}
    (h : ∀ (X Y : C) (x : F.obj X) (y : F.obj Y),
      TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y) a =
      TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y) b) :
    a = b := FiberEnd.tensor₂_ext k F h

example {a b : End F ⊗[k] (End F ⊗[k] End F)}
    (h : ∀ (X Y Z : C) (x : F.obj X) (y : F.obj Y) (z : F.obj Z),
      TensorProduct.map (endEvaluation F X x)
        (TensorProduct.map (endEvaluation F Y y) (endEvaluation F Z z)) a =
      TensorProduct.map (endEvaluation F X x)
        (TensorProduct.map (endEvaluation F Y y) (endEvaluation F Z z)) b) :
    a = b := FiberEnd.tensor_ext k F h

example {a b : (End F ⊗[k] End F) ⊗[k] End F}
    (h : ∀ (X Y Z : C) (x : F.obj X) (y : F.obj Y) (z : F.obj Z),
      TensorProduct.map (TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y))
        (endEvaluation F Z z) a =
      TensorProduct.map (TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y))
        (endEvaluation F Z z) b) :
    a = b := FiberEnd.tensorLeft_ext k F h

#print axioms FiberEnd.ext
#print axioms FiberEnd.exists_bijective_evaluation
#print axioms FiberEnd.finiteDimensional
#print axioms FiberEnd.tensor₂_ext
#print axioms FiberEnd.tensor_ext
#print axioms FiberEnd.tensorLeft_ext
