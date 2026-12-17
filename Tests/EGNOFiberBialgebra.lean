/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:20:06 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Bialgebra

/-! EGNO 5.2.1, including the bundled fiber functor and the weaker left-exact form. -/

open CategoryTheory Limits MonoidalCategory CatLib CatLib.FiberEnd
open scoped TensorProduct

noncomputable section
universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C] [MonoidalCategory C] (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

example (h : IsFiberFunctor k F) : Bialgebra k (End F) := ofFiberFunctor k F h

example (h : IsFiberFunctor k F) : FiniteDimensional k (End F) :=
  finite_of_fiberFunctor k F h

variable [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]
attribute [local instance] FiberEnd.bialgebra

example (a b : End F) :
    Coalgebra.comul (R := k) (a * b) = comul k F a * comul k F b :=
  map_mul (comul k F) a b

example (a : End F) (X Y : C) :
    (externalEndAlgEquiv k F F (Coalgebra.comul (R := k) a)).asHom.app (X,Y) =
      (Functor.Monoidal.μIso F X Y).hom ≫ a.asHom.app (X ⊗ Y) ≫
        (Functor.Monoidal.μIso F X Y).inv :=
  comul_app k F a X Y

example (a : End F) (v : F.obj (𝟙_ C)) :
    (a.asHom.app (𝟙_ C)).hom v = Coalgebra.counit (R := k) a • v :=
  app_unit k F a v

#print axioms triple_coherence
#print axioms triple_naturality
#print axioms eval_left_iterate
#print axioms eval_right_iterate
#print axioms coassoc
#print axioms FiberEnd.bialgebra
#print axioms ofFiberFunctor
#print axioms finite_of_fiberFunctor
#print axioms comulAlgHom_eq
#print axioms counitAlgHom_eq
