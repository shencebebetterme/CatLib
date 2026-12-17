/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:13:24 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RepresentationCentralizer

/-! # Restriction of central objects with neutral carrier (EGNO 8.23.11)

A central object whose carrier lies in the neutral component has a
half-braiding with every neutral object. These restrictions give the
braided tensor functor H in the proof.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)

/-- The full subcategory of central objects whose underlying objects are neutral. -/
def neutralCarriers : ObjectProperty (Center C) := fun Z => γ.component k C 1 Z.1

instance : γ.neutralCarriers.IsMonoidal where
  prop_unit := (γ.component k C 1).prop_unit
  prop_tensor _ _ hx hy := (γ.component k C 1).prop_tensor hx hy

local notation "E" => γ.neutralCarriers.FullSubcategory
local notation "B" => γ.Component 1
local notation "P" => γ.component k C 1

/-- The same carrier, equipped with the original half-braiding on the
neutral component. -/
def neutralRestrictionObj (Z : E) : Center B :=
  ⟨⟨Z.obj.1,Z.property⟩, {
    β := fun X => (P).isoMk (Z.obj.2.β X.obj)
    monoidal := fun X Y => ObjectProperty.hom_ext _ (Z.obj.2.monoidal X.obj Y.obj)
    naturality := fun {_ _} f => ObjectProperty.hom_ext _ (Z.obj.2.naturality f.hom) }⟩

/-- Restriction of half-braidings to the neutral component. -/
def neutralRestriction : E ⥤ Center B where
  obj := γ.neutralRestrictionObj
  map f := ⟨(P).homMk f.hom.f, fun X => ObjectProperty.hom_ext _ (f.hom.comm X.obj)⟩

/-- Restriction preserves the tensor comparisons and the canonical braidings. -/
instance neutralRestrictionMonoidal : γ.neutralRestriction.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Iso.refl _
  μIso := fun X Y => Iso.refl _
  μIso_hom_natural_left := fun f Z => Center.ext _ _ (ObjectProperty.hom_ext _ (by simp [neutralRestriction, neutralRestrictionObj]))
  μIso_hom_natural_right := fun X f => Center.ext _ _ (ObjectProperty.hom_ext _ (by simp [neutralRestriction, neutralRestrictionObj]))
  associativity := fun X Y Z => Center.ext _ _ (ObjectProperty.hom_ext _ (by simp [neutralRestriction, neutralRestrictionObj]))
  left_unitality := fun X => Center.ext _ _ (ObjectProperty.hom_ext _ (by simp [neutralRestriction, neutralRestrictionObj]))
  right_unitality := fun X => Center.ext _ _ (ObjectProperty.hom_ext _ (by simp [neutralRestriction, neutralRestrictionObj])) }

instance neutralRestrictionBraided : γ.neutralRestriction.Braided where
  braided X Y := by
    apply Center.ext
    apply ObjectProperty.hom_ext
    change 𝟙 _ ≫ (X.obj.2.β Y.obj.1).hom = (X.obj.2.β Y.obj.1).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

end CatLib.FusionGrading

