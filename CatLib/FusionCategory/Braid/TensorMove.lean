/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:11:31 +08:00
-/
module

public import CatLib.FusionCategory.Braid.DistinctRows
public import CatLib.FusionCategory.Braid.BlockValue

/-! # Tensoring projectors that move through a crossing -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

theorem tensor_move (X Y : Center C) (U : C)
    {p r : X.1 ⟶ X.1} {q s : Y.1 ⟶ Y.1}
    (l : p ▷ U ≫ (X.2.β U).hom = (X.2.β U).hom ≫ U ◁ r)
    (h : q ▷ U ≫ (Y.2.β U).hom = (Y.2.β U).hom ≫ U ◁ s) :
    (p ⊗ₘ q) ▷ U ≫ ((X ⊗ Y : Center C).2.β U).hom =
      ((X ⊗ Y : Center C).2.β U).hom ≫ U ◁ (r ⊗ₘ s) := by
  let a := (X.2.β U).hom
  let b := (Y.2.β U).hom
  have one : (p ⊗ₘ (q ▷ U)) ≫ X.1 ◁ b = X.1 ◁ b ≫ (p ⊗ₘ (U ◁ s)) := by
    rw [← id_tensorHom,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,h,
      Category.comp_id,Category.id_comp]
  have two : ((p ▷ U) ⊗ₘ s) ≫ a ▷ Y.1 = a ▷ Y.1 ≫ ((U ◁ r) ⊗ₘ s) := by
    rw [← tensorHom_id a,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,l,
      Category.comp_id,Category.id_comp]
  change (p ⊗ₘ q) ▷ U ≫ (α_ _ _ _).hom ≫ X.1 ◁ b ≫ (α_ _ _ _).inv ≫
      a ▷ Y.1 ≫ (α_ _ _ _).hom = ((α_ _ _ _).hom ≫ X.1 ◁ b ≫ (α_ _ _ _).inv ≫
      a ▷ Y.1 ≫ (α_ _ _ _).hom) ≫ U ◁ (r ⊗ₘ s)
  rw [← tensorHom_id,associator_naturality_assoc,tensorHom_id,← Category.assoc _ (X.1 ◁ b),one,
    Category.assoc,← id_tensorHom U s,associator_inv_naturality_assoc,tensorHom_id,
    ← Category.assoc _ (a ▷ Y.1),two,Category.assoc,← id_tensorHom U r,associator_naturality,
    id_tensorHom]
  simp only [Category.assoc]

end CatLib.DiagonalBraid
