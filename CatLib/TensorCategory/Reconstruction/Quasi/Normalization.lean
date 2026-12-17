/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:29:38 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.Counit
public import CatLib.TensorCategory.Reconstruction.Quasi.Associator

/-!
# Normalization of the reconstructed associator (EGNO (5.24))

Inserting the chosen unit vector in the middle of (5.20) turns its two
comparison maps into the two sides of the triangle identity. Evaluating
the middle tensor factor by the counit implements this insertion.
-/

@[expose] public section
noncomputable section

namespace CatLib.FiberEnd

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)

private theorem tensorIso_naturality_apply {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (x : F.obj X) (y : F.obj Y) :
    (J.tensorIso.hom.app (X', Y')).hom ((F.map f).hom x ⊗ₜ[k] (F.map g).hom y) =
      (F.map (f ⊗ₘ g)).hom ((J.tensorIso.hom.app (X, Y)).hom (x ⊗ₜ[k] y)) :=
  congrArg (fun t => ModuleCat.Hom.hom t (x ⊗ₜ[k] y)) (quasiTensorIso_naturality k F J f g)

/-- With the unit vector in the middle, the transported associator is the identity. -/
theorem quasiAssociatorIso_unit (hJ : J.IsNormalized) {X Z : C} (x : F.obj X) (z : F.obj Z) :
    (quasiAssociatorIso k F J X (𝟙_ C) Z).hom.hom
      (x ⊗ₜ[k] (quasiUnitEquiv k F J 1 ⊗ₜ[k] z)) = x ⊗ₜ[k] (quasiUnitEquiv k F J 1 ⊗ₜ[k] z) := by
  apply (quasiRightTriple k F J X (𝟙_ C) Z).toLinearEquiv.injective
  have hc := congrArg (fun t => ModuleCat.Hom.hom t (x ⊗ₜ[k] (quasiUnitEquiv k F J 1 ⊗ₜ[k] z)))
    (quasiAssociatorIso_compare k F J X (𝟙_ C) Z)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  change (quasiRightTriple k F J X (𝟙_ C) Z).hom.hom
    ((quasiAssociatorIso k F J X (𝟙_ C) Z).hom.hom _) =
    (quasiRightTriple k F J X (𝟙_ C) Z).hom.hom _
  rw [hc]
  change (F.map (α_ X (𝟙_ C) Z).hom).hom ((J.tensorIso.hom.app (X ⊗ 𝟙_ C, Z)).hom
    ((J.tensorIso.hom.app (X, 𝟙_ C)).hom (x ⊗ₜ[k] quasiUnitEquiv k F J 1) ⊗ₜ[k] z)) =
    (J.tensorIso.hom.app (X, 𝟙_ C ⊗ Z)).hom
      (x ⊗ₜ[k] (J.tensorIso.hom.app (𝟙_ C, Z)).hom (quasiUnitEquiv k F J 1 ⊗ₜ[k] z))
  have hl := tensorIso_naturality_apply k F J (ρ_ X).inv (𝟙 Z) x z
  have hr := tensorIso_naturality_apply k F J (𝟙 X) (λ_ Z).inv x z
  simp only [F.map_id, ModuleCat.hom_id, LinearMap.id_apply, tensorHom_id, id_tensorHom] at hl hr
  rw [quasi_right_unit_vector k F J hJ, quasi_left_unit_vector k F J hJ, hl, hr,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp, triangle_assoc_comp_right_inv]

private theorem eval_middle_counit {X Z : C} (x : F.obj X) (z : F.obj Z)
    (t : End F ⊗[k] (End F ⊗[k] End F)) :
    TensorProduct.map (endEvaluation F X x) (endEvaluation F Z z)
      ((((TensorProduct.lid k (End F)).toLinearMap.comp
        ((quasiCounit k F J).toLinearMap.rTensor (End F))).lTensor (End F)) t) =
    TensorProduct.map LinearMap.id ((TensorProduct.lid k (F.obj Z)).toLinearMap.comp
      ((quasiUnitEquiv k F J).symm.toLinearMap.rTensor (F.obj Z)))
      (TensorProduct.map (endEvaluation F X x)
        (TensorProduct.map (endEvaluation F _ (quasiUnitEquiv k F J 1)) (endEvaluation F Z z)) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply]
    exact congrArg (TensorProduct.tmul k (endEvaluation F X x a))
      (eval_counit_left k F (quasiUnitEquiv k F J) z b)
  | add t u ht hu => simp only [map_add, ht, hu]

variable [FiniteAbelianCategory k C]

/-- EGNO (5.24). Applying the counit to the middle tensor factor of Φ gives the identity. -/
theorem quasiAssociator_normalized (hJ : J.IsNormalized) :
    (((TensorProduct.lid k (End F)).toLinearMap.comp
      ((quasiCounit k F J).toLinearMap.rTensor (End F))).lTensor (End F))
        (quasiAssociator k F J).val = 1 := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  refine tensor₂_ext k F fun X Z x z => ?_
  rw [eval_middle_counit, quasiAssociator_apply, quasiAssociatorIso_unit k F J hJ,
    TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    TensorProduct.lid_tmul, one_smul, Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
  rfl

end CatLib.FiberEnd
