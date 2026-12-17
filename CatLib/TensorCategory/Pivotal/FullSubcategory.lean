/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:22:50 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Restriction
public import CatLib.TensorCategory.CactusTensor

/-! # Components of a pivot on a full rigid subcategory

The comparison between the ambient dual and the image of the chosen
dual is the identity for a full tensor subcategory with inherited duals.
Consequently both the pivotal map and the traces restrict strictly.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Frobenius.PivotalTransport
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

private theorem dualIso_id (X : C) : dualIso (Iso.refl X) = Iso.refl (Xᘁ : C) :=
  Iso.ext rightAdjointMate_id

namespace IsTensorSubcategory
variable [Abelian C] [MonoidalPreadditive C] {P : ObjectProperty C} [P.IsMonoidal]
  (h : IsTensorSubcategory P)

theorem evaluation (X : P.FullSubcategory) :
    letI := h.rigidCategory
    (ε_ X (Xᘁ : P.FullSubcategory)).hom = ε_ X.obj (X.objᘁ : C) := by
  let := h.rigidCategory
  change P.ι.map (P.ι.preimage (X := (Xᘁ : P.FullSubcategory) ⊗ X)
    (Y := 𝟙_ P.FullSubcategory) (𝟙 _ ≫ ε_ X.obj (X.objᘁ : C) ≫ 𝟙 _)) = _
  rw [Functor.map_preimage, Category.id_comp, Category.comp_id]

theorem coevaluation (X : P.FullSubcategory) :
    letI := h.rigidCategory
    (η_ X (Xᘁ : P.FullSubcategory)).hom = η_ X.obj (X.objᘁ : C) := by
  let := h.rigidCategory
  change P.ι.map (P.ι.preimage (X := 𝟙_ P.FullSubcategory)
    (Y := X ⊗ (Xᘁ : P.FullSubcategory)) (𝟙 _ ≫ η_ X.obj (X.objᘁ : C) ≫ 𝟙 _)) = _
  rw [Functor.map_preimage, Category.id_comp, Category.comp_id]

theorem dualComparison_eq (X : P.FullSubcategory) :
    letI := h.rigidCategory
    dualComparison P.ι X = Iso.refl (X.objᘁ : C) := by
  let := h.rigidCategory
  symm
  apply rightDualIso_unique
  change η_ X.obj (X.objᘁ : C) ≫ X.obj ◁ 𝟙 _ =
    𝟙 _ ≫ (η_ X (Xᘁ : P.FullSubcategory)).hom ≫ 𝟙 _
  rw [h.coevaluation, whiskerLeft_id, Category.id_comp, Category.comp_id, Category.comp_id]

theorem pivotal_component (p : PivotalStructure C) (X : P.FullSubcategory) :
    letI := h.rigidCategory
    ((p.restrict P.ι).iso.hom.app X).hom = p.iso.hom.app X.obj := by
  let := h.rigidCategory
  have e := p.restrict_component P.ι X
  rw [doubleComparison, h.dualComparison_eq, h.dualComparison_eq] at e
  erw [dualIso_id] at e
  change ((p.restrict P.ι).iso.hom.app X).hom ≫ 𝟙 ((X.objᘁ : C)ᘁ : C) ≫ 𝟙 _ = p.iso.hom.app X.obj at e
  erw [Category.id_comp, Category.comp_id] at e
  exact e

end IsTensorSubcategory

namespace Cactus
variable (c : Cactus C)

theorem dualComparison_eq (X : c.good.FullSubcategory) :
    dualComparison c.good.ι X = Iso.refl (X.objᘁ : C) := by
  symm
  apply rightDualIso_unique
  change η_ X.obj (X.objᘁ : C) ≫ X.obj ◁ 𝟙 _ =
    𝟙 _ ≫ η_ X.obj (X.objᘁ : C) ≫ 𝟙 _
  rw [whiskerLeft_id, Category.id_comp, Category.comp_id]

theorem pivotal_component (p : PivotalStructure C) (X : c.good.FullSubcategory) :
    ((p.restrict c.good.ι).iso.hom.app X).hom = p.iso.hom.app X.obj := by
  have e := p.restrict_component c.good.ι X
  rw [doubleComparison, c.dualComparison_eq, c.dualComparison_eq] at e
  erw [dualIso_id] at e
  change ((p.restrict c.good.ι).iso.hom.app X).hom ≫ 𝟙 ((X.objᘁ : C)ᘁ : C) ≫ 𝟙 _ =
    p.iso.hom.app X.obj at e
  erw [Category.id_comp, Category.comp_id] at e
  exact e

theorem pivotal_trace (p : PivotalStructure C) {X : c.good.FullSubcategory} (f : X ⟶ X) :
    ((p.restrict c.good.ι).leftTrace f).hom = p.leftTrace f.hom := by
  have e := p.restrict_leftTrace c.good.ι f
  change _ = 𝟙 _ ≫ ((p.restrict c.good.ι).leftTrace f).hom ≫ 𝟙 _ at e
  rw [Category.id_comp, Category.comp_id] at e
  exact e.symm

end Cactus
end CatLib
