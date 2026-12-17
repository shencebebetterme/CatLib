/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:17:50 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Comultiplication

/-! EGNO 5.2.1 and the underlying coproduct in 5.12.4. -/

noncomputable section
open CatLib CatLib.FiberEnd CategoryTheory Limits MonoidalCategory
open scoped MonoidalCategory.ExternalProduct TensorProduct

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [FiniteAbelianCategory k C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{w} k)

section
variable [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
  [∀ X, FiniteDimensional k (F.obj X)] [F.Monoidal]

example : End F →ₐ[k] End F ⊗[k] End F := comul k F

example : comul k F 1 = 1 := map_one _

example (a b : End F) : comul k F (a * b) = comul k F a * comul k F b :=
  map_mul _ _ _

example (a : End F) (X Y : C) :
    (externalEndAlgEquiv k F F (comul k F a)).asHom.app (X, Y) =
      (Functor.Monoidal.μIso F X Y).hom ≫ a.asHom.app (X ⊗ Y) ≫
        (Functor.Monoidal.μIso F X Y).inv :=
  comul_app k F a X Y

example (a : End F) {X Y : C} (x : F.obj X) (y : F.obj Y) :
    TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y) (comul k F a) =
      (Functor.Monoidal.μIso F X Y).inv.hom
        ((a.asHom.app (X ⊗ Y)).hom ((Functor.Monoidal.μIso F X Y).hom.hom (x ⊗ₜ[k] y))) :=
  comul_apply k F a x y

end

example (J : QuasiFiberStructure k F) : End F →ₐ[k] End F ⊗[k] End F :=
  quasiComul k F J

example (J : QuasiFiberStructure k F) (a : End F) {X Y : C} (x : F.obj X) (y : F.obj Y) :
    TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y) (quasiComul k F J a) =
      (J.tensorIso.inv.app (X, Y)).hom
        ((a.asHom.app (X ⊗ Y)).hom ((J.tensorIso.hom.app (X, Y)).hom (x ⊗ₜ[k] y))) :=
  quasiComul_apply k F J a x y

#print axioms FiberEnd.tensorEnd
#print axioms FiberEnd.externalTensorIso
#print axioms FiberEnd.externalComul
#print axioms FiberEnd.externalComul_app
#print axioms FiberEnd.comulOfTensorIso
#print axioms FiberEnd.external_comulOfTensorIso
#print axioms FiberEnd.comulOfTensorIso_apply
#print axioms FiberEnd.comul
#print axioms FiberEnd.comul_app
#print axioms FiberEnd.comul_apply
#print axioms FiberEnd.quasiComul
#print axioms FiberEnd.quasiComul_apply
