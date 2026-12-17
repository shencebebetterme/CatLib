/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:19:05 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Counit

/-! EGNO 5.2.1. The two counit equations have the form required by `Bialgebra.ofAlgHom`. -/

open CategoryTheory Limits MonoidalCategory CatLib CatLib.FiberEnd

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

example (a : End F) (x : F.obj (𝟙_ C)) :
    (a.asHom.app (𝟙_ C)).hom x = counit k F a • x :=
  app_unit k F a x

variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

noncomputable example (h : (Algebra.TensorProduct.assoc k k k (End F) (End F) (End F)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comul k F) (.id k (End F))).comp (comul k F))
      = (Algebra.TensorProduct.map (.id k (End F)) (comul k F)).comp (comul k F)) :
    Bialgebra k (End F) :=
  Bialgebra.ofAlgHom (comul k F) (counit k F) h
    (rTensor_counit_comul k F) (lTensor_counit_comul k F)

#print axioms CatLib.FiberEnd.counit
#print axioms CatLib.FiberEnd.counit_apply
#print axioms CatLib.FiberEnd.app_unit
#print axioms CatLib.FiberEnd.comul_unit_left
#print axioms CatLib.FiberEnd.comul_unit_right
#print axioms CatLib.FiberEnd.rTensor_counit_comul
#print axioms CatLib.FiberEnd.lTensor_counit_comul
