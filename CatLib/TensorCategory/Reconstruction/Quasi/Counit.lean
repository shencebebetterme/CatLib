/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:28:16 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Counit
public import CatLib.HopfAlgebra.Quantum.FiberGauge

/-!
# The counit of a reconstructed quasi-bialgebra (EGNO (5.23))

Normalization of the tensor comparisons at the unit suffices for both counit
identities. No compatibility with associators is needed.
-/

@[expose] public section
noncomputable section

namespace CatLib.FiberEnd

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)

/-- The identification of the ground field with the fiber of the tensor unit. -/
def quasiUnitEquiv : k ≃ₗ[k] F.obj (𝟙_ C) :=
  J.unitIso.toLinearEquiv

/-- The character given by the component at the tensor unit. -/
def quasiCounit : End F →ₐ[k] k :=
  counitOfUnit k F (quasiUnitEquiv k F J)

theorem quasiCounit_apply (a : End F) :
    quasiCounit k F J a = (quasiUnitEquiv k F J).symm
      ((a.asHom.app (𝟙_ C)).hom (quasiUnitEquiv k F J 1)) := rfl

theorem quasi_app_unit (a : End F) (v : F.obj (𝟙_ C)) :
    (a.asHom.app (𝟙_ C)).hom v = quasiCounit k F J a • v :=
  app_unit_of_equiv k F (quasiUnitEquiv k F J) a v

theorem quasi_left_unit_vector (hJ : J.IsNormalized) {X : C} (x : F.obj X) :
    (J.tensorIso.hom.app (𝟙_ C, X)).hom (quasiUnitEquiv k F J 1 ⊗ₜ[k] x) =
      (F.map (λ_ X).inv).hom x := by
  apply (F.mapIso (λ_ X)).toLinearEquiv.injective
  refine Eq.trans ?_ ((F.mapIso (λ_ X)).toLinearEquiv.apply_symm_apply x).symm
  have h := congrArg (fun f => ModuleCat.Hom.hom f ((1 : k) ⊗ₜ[k] x)) (hJ.1 X)
  exact h.trans (by change TensorProduct.lid k (F.obj X) ((1 : k) ⊗ₜ[k] x) = x
                    rw [TensorProduct.lid_tmul, one_smul])

theorem quasi_right_unit_vector (hJ : J.IsNormalized) {X : C} (x : F.obj X) :
    (J.tensorIso.hom.app (X, 𝟙_ C)).hom (x ⊗ₜ[k] quasiUnitEquiv k F J 1) =
      (F.map (ρ_ X).inv).hom x := by
  apply (F.mapIso (ρ_ X)).toLinearEquiv.injective
  refine Eq.trans ?_ ((F.mapIso (ρ_ X)).toLinearEquiv.apply_symm_apply x).symm
  have h := congrArg (fun f => ModuleCat.Hom.hom f (x ⊗ₜ[k] (1 : k))) (hJ.2 X)
  exact h.trans (by change TensorProduct.rid k (F.obj X) (x ⊗ₜ[k] (1 : k)) = x
                    rw [TensorProduct.rid_tmul, one_smul])

variable [FiniteAbelianCategory k C]

/-- EGNO (5.23), applying the counit on the left. -/
theorem quasiCounit_left (hJ : J.IsNormalized) (a : End F) :
    TensorProduct.lid k (End F)
      ((quasiCounit k F J).toLinearMap.rTensor (End F) (quasiComul k F J a)) = a := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  exact counit_left_of_unit k F (quasiUnitEquiv k F J) a (quasiComul k F J a)
    (fun _ x => comulOfTensorIso_unit_left k F (quasiUnitEquiv k F J) J.tensorIso
      (fun x => quasi_left_unit_vector k F J hJ x) a x)

/-- EGNO (5.23), applying the counit on the right. -/
theorem quasiCounit_right (hJ : J.IsNormalized) (a : End F) :
    TensorProduct.rid k (End F)
      ((quasiCounit k F J).toLinearMap.lTensor (End F) (quasiComul k F J a)) = a := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  exact counit_right_of_unit k F (quasiUnitEquiv k F J) a (quasiComul k F J a)
    (fun _ x => comulOfTensorIso_unit_right k F (quasiUnitEquiv k F J) J.tensorIso
      (fun x => quasi_right_unit_vector k F J hJ x) a x)

end CatLib.FiberEnd
