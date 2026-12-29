/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:13:47 +08:00
-/
module

public import CatLib.FusionCategory.Center.RestrictionEigen
public import CatLib.CategoryTheory.Monoidal.GrothendieckBiproduct

/-! # The restricted induced unit in an extension by invertibles

Suppose every simple of the extension has a unique expression F(Xᵢ) ⊗ gⱼ,
where the gⱼ are invertible. Each coset contributes one copy of the image
of the restricted induced unit. This uses no associator formulas.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Restriction
open CategoryTheory MonoidalCategory GrothendieckRing Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
attribute [local instance] centerRigid fusionCategory_center Abelian.hasFiniteBiproducts

variable {C E : Type*} [Category* C] [Category* E] [FusionCategory ℂ C] [FusionCategory ℂ E]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass E)]

theorem averageUnit_eq_sum :
    averageUnit (C := C) = ∑ i : SimpleClass C, of i.rep * of (i.repᘁ : C) := by
  change of (⨁ fun i : SimpleClass C => (i.rep ⊗ 𝟙_ C) ⊗ i.repᘁ) = _
  rw [of_biproduct]
  simp only [of_tensor,of_unit,mul_one]

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass E)] in
private theorem coset_term (F : C ⥤ E) [F.Monoidal] [F.Additive]
    (X : C) (g Y : E) (inv : g ⊗ gᘁ ≅ 𝟙_ E) (e : Y ≅ F.obj X ⊗ g) :
    of Y * of (Yᘁ : E) = fusionMap ℂ F (of X * of (Xᘁ : C)) := by
  let d : F.obj (Xᘁ : C) ≅ (F.obj X)ᘁ := rightDualIso
    (mapExactPairing F X (Xᘁ)) (HasRightDual.exact (X := F.obj X))
  let et : (Yᘁ : E) ≅ (F.obj X ⊗ g)ᘁ :=
    ⟨e.invᘁ,e.homᘁ,by rw [← comp_rightAdjointMate,Iso.hom_inv_id,rightAdjointMate_id],
      by rw [← comp_rightAdjointMate,Iso.inv_hom_id,rightAdjointMate_id]⟩
  let z : (Yᘁ : E) ≅ (gᘁ : E) ⊗ (F.obj X)ᘁ :=
    et ≪≫ rightDualTensorIso (F.obj X) g
  rw [map_mul,fusionMap_of,fusionMap_of,of_iso d,of_iso e,of_iso z,
    of_tensor,of_tensor,← mul_assoc,mul_assoc (of (F.obj X)),← of_tensor (X := g),
    of_iso inv,of_unit,mul_one]

theorem averageUnit_scale {J : Type*} [Fintype J] (F : C ⥤ E) [F.Monoidal] [F.Additive]
    (g : J → E) (inv : ∀ j, Nonempty (g j ⊗ (g j)ᘁ ≅ 𝟙_ E))
    (e : SimpleClass C × J ≃ SimpleClass E)
    (labels : ∀ i j, Nonempty ((e (i,j)).rep ≅ F.obj i.rep ⊗ g j)) :
    averageUnit (C := E) = Fintype.card J • fusionMap ℂ F averageUnit := by
  rw [averageUnit_eq_sum,← e.sum_comp,Fintype.sum_prod_type,averageUnit_eq_sum,map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [fun j => coset_term F i.rep (g j) _ (inv j).some (labels i j).some]
  rw [Finset.sum_const,Finset.card_univ]

end CatLib.FusionCenter.Restriction
