/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:43:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SumUnitors

/-! # Unit constraints relative to a presented tensor unit -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C E : Type*} [Category* C] [Category* E] [MonoidalCategory C] [MonoidalCategory E]
    (F : C ⥤ E) [F.Monoidal] {X U : C} {A : E} (u : U ≅ 𝟙_ C) (e : F.obj X ≅ A)

theorem present_left :
    ((μIso F U X).symm ≪≫ (Iso.refl _ ⊗ᵢ e)).symm ≪≫
        F.mapIso ((u ⊗ᵢ Iso.refl X) ≪≫ λ_ X) ≪≫ e =
      ((F.mapIso u ≪≫ (εIso F).symm) ⊗ᵢ Iso.refl A) ≪≫ λ_ A := by
  ext
  simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,tensorIso_hom,Iso.refl_hom,
    tensorHom_id,εIso_inv]
  rw [Iso.inv_comp_eq]
  simp only [Iso.trans_hom,Iso.symm_hom,μIso_inv,tensorIso_hom,Iso.refl_hom,id_tensorHom,
    F.map_comp,map_whiskerRight,map_leftUnitor,Category.assoc,μ_δ_assoc,
    comp_whiskerRight,whisker_exchange_assoc,leftUnitor_naturality]

theorem present_right :
    ((μIso F X U).symm ≪≫ (e ⊗ᵢ Iso.refl _)).symm ≪≫
        F.mapIso ((Iso.refl X ⊗ᵢ u) ≪≫ ρ_ X) ≪≫ e =
      (Iso.refl A ⊗ᵢ (F.mapIso u ≪≫ (εIso F).symm)) ≪≫ ρ_ A := by
  ext
  simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,tensorIso_hom,Iso.refl_hom,
    id_tensorHom,εIso_inv]
  rw [Iso.inv_comp_eq]
  simp only [Iso.trans_hom,Iso.symm_hom,μIso_inv,tensorIso_hom,Iso.refl_hom,tensorHom_id,
    F.map_comp,map_whiskerLeft,map_rightUnitor,Category.assoc,μ_δ_assoc,
    whiskerLeft_comp,← whisker_exchange_assoc,rightUnitor_naturality]

end CatLib.Frobenius.FusionTree
