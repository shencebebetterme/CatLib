/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:42:39 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossingSquare

/-! # Changing the distinguished strand of a crossing square -/

@[expose] public section
noncomputable section
namespace CatLib.CrossingSquare
open CategoryTheory MonoidalCategory RelativeHalfBraiding Category
variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y Z : C}
set_option backward.isDefEq.respectTransparency false

variable (a : X ⊗ Y ≅ Y ⊗ X) (b : X ⊗ Z ≅ Z ⊗ X) (f : Y ⊗ Z ≅ Z ⊗ Y)

theorem interchange :
    CrossingSquare (crossTests a b) (crossTests b a) f.hom ↔
      a.hom ▷ Z ≫ (crossProduct f b).hom = (crossProduct b f).hom ≫ Z ◁ a.hom := by
  unfold CrossingSquare
  rw [← cancel_epi (α_ X Y Z).hom,← cancel_mono (α_ Z Y X).hom]
  simp only [crossTests,crossProduct,Iso.trans_hom,Iso.symm_hom,
    whiskerLeftIso_hom,whiskerRightIso_hom,assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id,
    comp_id]
  exact eq_comm

theorem rotate
    (h : CrossingSquare (crossTests a b) (crossTests b a) f.hom) :
    CrossingSquare (crossTests f a.symm) (crossTests a.symm f) b.inv := by
  apply CrossingSquare.symm (e := b)
  rw [interchange,Iso.symm_hom]
  rw [interchange] at h
  apply (cancel_epi (a.hom ▷ Z)).mp
  rw [← comp_whiskerRight_assoc,Iso.hom_inv_id,id_whiskerRight,id_comp,
    ← assoc,h,assoc,← whiskerLeft_comp,Iso.hom_inv_id,whiskerLeft_id,comp_id]

theorem inverse_product :
    crossTests b.symm f.symm = (crossProduct b f).symm := by
  apply Iso.ext
  simp only [crossTests,crossProduct,Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,Iso.symm_inv,
    whiskerLeftIso_hom,whiskerRightIso_hom,whiskerLeftIso_inv,whiskerRightIso_inv,assoc]

theorem inverse {u : Y ⊗ X ≅ X ⊗ Y} {v : Z ⊗ X ≅ X ⊗ Z} {p : Y ⟶ Z}
    (h : p ▷ X ≫ v.hom = u.hom ≫ X ◁ p) : CrossingSquare u.symm v.symm p := by
  unfold CrossingSquare
  apply (cancel_epi u.hom).mp
  rw [Iso.symm_hom,Iso.symm_hom,← assoc,← h,assoc,Iso.hom_inv_id,comp_id,Iso.hom_inv_id_assoc]

end CatLib.CrossingSquare
