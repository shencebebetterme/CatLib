/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:30:04 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Quasi.Normalization

/-! EGNO 5.12.4. Both counit laws and the normalization equation for Φ. -/

open CategoryTheory MonoidalCategory CatLib CatLib.FiberEnd
open scoped TensorProduct

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)

example (a : End F) (v : F.obj (𝟙_ C)) :
    (a.asHom.app (𝟙_ C)).hom v = quasiCounit k F J a • v :=
  quasi_app_unit k F J a v

example (hJ : J.IsNormalized) (X Z : C) (x : F.obj X) (z : F.obj Z) :
    (quasiAssociatorIso k F J X (𝟙_ C) Z).hom.hom (x ⊗ₜ[k] (quasiUnitEquiv k F J 1 ⊗ₜ[k] z)) =
      x ⊗ₜ[k] (quasiUnitEquiv k F J 1 ⊗ₜ[k] z) :=
  quasiAssociatorIso_unit k F J hJ x z

variable [FiniteAbelianCategory k C]

example (hJ : J.IsNormalized) (a : End F) :
    TensorProduct.lid k (End F)
      ((quasiCounit k F J).toLinearMap.rTensor (End F) (quasiComul k F J a)) = a :=
  quasiCounit_left k F J hJ a

example (hJ : J.IsNormalized) (a : End F) :
    TensorProduct.rid k (End F)
      ((quasiCounit k F J).toLinearMap.lTensor (End F) (quasiComul k F J a)) = a :=
  quasiCounit_right k F J hJ a

example (hJ : J.IsNormalized) :
    (((TensorProduct.lid k (End F)).toLinearMap.comp
      ((quasiCounit k F J).toLinearMap.rTensor (End F))).lTensor (End F))
        (quasiAssociator k F J).val = 1 :=
  quasiAssociator_normalized k F J hJ

#print axioms CatLib.FiberEnd.quasiCounit
#print axioms CatLib.FiberEnd.quasiCounit_apply
#print axioms CatLib.FiberEnd.quasi_app_unit
#print axioms CatLib.FiberEnd.quasiCounit_left
#print axioms CatLib.FiberEnd.quasiCounit_right
#print axioms CatLib.FiberEnd.quasiAssociatorIso_unit
#print axioms CatLib.FiberEnd.quasiAssociator_normalized
