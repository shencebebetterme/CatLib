/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 20:36:51 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTensor

/-! # Crossing supported objects in the relative center

If a relative central object's underlying object belongs to the testing full
subcategory, all relative half-braidings can be evaluated on it. The resulting
interchange is itself an isomorphism of relative central objects.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.RelativeCenter
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {P : ObjectProperty C} [P.IsMonoidal]

/-- The relative hexagon for a full monoidal subcategory inclusion. -/
theorem inclusion_hexagon (X : RelativeCenter P.ι) (U V : P.FullSubcategory) :
    (X.2.β (U ⊗ V)).hom = (α_ X.1 U.obj V.obj).inv ≫ (X.2.β U).hom ▷ V.obj ≫
      (α_ U.obj X.1 V.obj).hom ≫ U.obj ◁ (X.2.β V).hom ≫ (α_ U.obj V.obj X.1).inv := by
  have h := X.2.monoidal U V
  change X.1 ◁ 𝟙 _ ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 _ ▷ X.1 at h
  simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id] at h
  exact h

/-- A relative central object crosses every supported relative central object. -/
def crossingSupported (X Y : RelativeCenter P.ι) (hy : P Y.1) : X ⊗ Y ≅ Y ⊗ X := by
  let T : P.FullSubcategory := ⟨Y.1,hy⟩
  apply isoMk (X.2.β T)
  intro U
  have nat := X.2.naturality (P.homMk (X := T ⊗ U) (Y := U ⊗ T) (Y.2.β U).hom)
  change X.1 ◁ (Y.2.β U).hom ≫ (X.2.β (U ⊗ T)).hom = (X.2.β (T ⊗ U)).hom ≫ (Y.2.β U).hom ▷ X.1 at nat
  rw [inclusion_hexagon, inclusion_hexagon] at nat
  change (X.2.β T).hom ▷ U.obj ≫ (RelativeHalfBraiding.crossProduct (Y.2.β U) (X.2.β U)).hom =
    (RelativeHalfBraiding.crossProduct (X.2.β U) (Y.2.β U)).hom ≫ U.obj ◁ (X.2.β T).hom
  change (X.2.β T).hom ▷ U.obj ≫ (α_ Y.1 X.1 U.obj).hom ≫ Y.1 ◁ (X.2.β U).hom ≫
    (α_ Y.1 U.obj X.1).inv ≫ (Y.2.β U).hom ▷ X.1 ≫ (α_ U.obj Y.1 X.1).hom =
    ((α_ X.1 Y.1 U.obj).hom ≫ X.1 ◁ (Y.2.β U).hom ≫ (α_ X.1 U.obj Y.1).inv ≫
      (X.2.β U).hom ▷ Y.1 ≫ (α_ U.obj X.1 Y.1).hom) ≫ U.obj ◁ (X.2.β T).hom
  calc
    _ = (α_ X.1 Y.1 U.obj).hom ≫ ((α_ X.1 Y.1 U.obj).inv ≫ (X.2.β T).hom ▷ U.obj ≫
        (α_ Y.1 X.1 U.obj).hom ≫ Y.1 ◁ (X.2.β U).hom ≫ (α_ Y.1 U.obj X.1).inv) ≫
        (Y.2.β U).hom ▷ X.1 ≫ (α_ U.obj Y.1 X.1).hom := by monoidal
    _ = (α_ X.1 Y.1 U.obj).hom ≫ (X.1 ◁ (Y.2.β U).hom ≫ (α_ X.1 U.obj Y.1).inv ≫
      (X.2.β U).hom ▷ Y.1 ≫ (α_ U.obj X.1 Y.1).hom ≫ U.obj ◁ (X.2.β T).hom ≫ (α_ U.obj Y.1 X.1).inv) ≫ (α_ U.obj Y.1 X.1).hom := by
      rw [← Category.assoc _ ((Y.2.β U).hom ▷ X.1), ← nat]
    _ = _ := by monoidal

end CatLib.RelativeCenter
