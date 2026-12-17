/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:03:44 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Module

/-! # The strict 2-category of local modules over a braided algebra

The object data are a right module and a holonomy. On each pair of
objects we take the full subcategory of strong module maps satisfying
equation (24). All three coherence isomorphisms of the module bicategory
lift, as do whiskerings. The resulting forgetful strict 2-functor is
fully faithful on each hom category.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Algebra
open RightModule
variable {A : B} {S : Algebra G A} {b : Braiding G} {k : S.Braided b}

/-- A local module over a braided algebra in the ambient Gray monoid. -/
structure LocalModule (k : S.Braided b) where
  /-- The underlying right module. -/
  base : S.Module
  /-- Holonomy of the action. -/
  holonomy : base.action.Holonomy k

namespace LocalModule

/-- Locality is an object property in the right module hom category. -/
abbrev maps (M N : LocalModule k) : ObjectProperty (M.base ⟶ N.base) :=
  M.holonomy.Compatible N.holonomy

instance : Quiver (LocalModule k) where
  Hom M N := (maps M N).FullSubcategory

/-- Local module 2-cells are all module 2-cells between local maps. -/
instance bicategory : Bicategory (LocalModule k) where
  id M := M.holonomy.id
  comp F H := Holonomy.comp F H
  homCategory M N := inferInstanceAs (Category (maps M N).FullSubcategory)
  whiskerLeft F _ _ t := ObjectProperty.homMk (F.obj ◁ t.hom)
  whiskerRight t H := ObjectProperty.homMk (t.hom ▷ H.obj)
  associator F H J := ObjectProperty.isoMk _ (α_ F.obj H.obj J.obj)
  leftUnitor F := ObjectProperty.isoMk _ (λ_ F.obj)
  rightUnitor F := ObjectProperty.isoMk _ (ρ_ F.obj)
  whiskerLeft_id F H := ObjectProperty.hom_ext _ (Bicategory.whiskerLeft_id F.obj H.obj)
  whiskerLeft_comp F _ _ _ u v := ObjectProperty.hom_ext _ (Bicategory.whiskerLeft_comp F.obj u.hom v.hom)
  id_whiskerLeft u := ObjectProperty.hom_ext _ (Bicategory.id_whiskerLeft u.hom)
  comp_whiskerLeft F H _ _ u := ObjectProperty.hom_ext _ (Bicategory.comp_whiskerLeft F.obj H.obj u.hom)
  id_whiskerRight F H := ObjectProperty.hom_ext _ (Bicategory.id_whiskerRight F.obj H.obj)
  comp_whiskerRight u v H := ObjectProperty.hom_ext _ (Bicategory.comp_whiskerRight u.hom v.hom H.obj)
  whiskerRight_id u := ObjectProperty.hom_ext _ (Bicategory.whiskerRight_id u.hom)
  whiskerRight_comp u F H := ObjectProperty.hom_ext _ (Bicategory.whiskerRight_comp u.hom F.obj H.obj)
  whisker_assoc F _ _ u H := ObjectProperty.hom_ext _ (Bicategory.whisker_assoc F.obj u.hom H.obj)
  whisker_exchange u v := ObjectProperty.hom_ext _ (Bicategory.whisker_exchange u.hom v.hom)
  pentagon F H J L := ObjectProperty.hom_ext _ (Bicategory.pentagon F.obj H.obj J.obj L.obj)
  triangle F H := ObjectProperty.hom_ext _ (Bicategory.triangle F.obj H.obj)

/-- Lifting identity comparisons to a full subcategory. -/
theorem lift_identity {C : Type*} [Category* C] {P : ObjectProperty C}
    {F H : P.FullSubcategory} {e : F.obj ≅ H.obj} (h : IsIdentity e) :
    IsIdentity (P.isoMk (X := F) (Y := H) e) := by
  obtain ⟨f,hf⟩ := F
  obtain ⟨g,hg⟩ := H
  obtain ⟨p, rfl⟩ := h
  change f = g at p
  subst g
  exact ⟨rfl, rfl⟩

theorem left {M N : LocalModule k} (F : M ⟶ N) : IsIdentity (λ_ F) :=
  lift_identity (F := 𝟙 M ≫ F) (H := F) (Module.left F.obj)

theorem right {M N : LocalModule k} (F : M ⟶ N) : IsIdentity (ρ_ F) :=
  lift_identity (F := F ≫ 𝟙 N) (H := F) (Module.right F.obj)

theorem assoc {M N P Q : LocalModule k} (F : M ⟶ N) (H : N ⟶ P) (J : P ⟶ Q) :
    IsIdentity (α_ F H J) :=
  lift_identity (F := (F ≫ H) ≫ J) (H := F ≫ H ≫ J) (Module.assoc F.obj H.obj J.obj)

/-- Local maps inherit strict 1-cell composition. -/
instance strict : Strict (LocalModule k) where
  id_comp F := (left F).choose
  comp_id F := (right F).choose
  assoc F H J := (assoc F H J).choose
  leftUnitor_eqToIso F := (left F).choose_spec
  rightUnitor_eqToIso F := (right F).choose_spec
  associator_eqToIso F H J := (assoc F H J).choose_spec

/-- The strict 2-functor forgetting holonomy. -/
def forget (k : S.Braided b) : StrictPseudofunctor (LocalModule k) S.Module :=
  StrictPseudofunctor.mk'' {
    obj := base
    map F := F.obj
    map₂ u := u.hom
    map₂_id _ := rfl
    map₂_comp _ _ := rfl
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left := by
      intros
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    map₂_whisker_right := by
      intros
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl }

/-- Forgetting holonomy is fully faithful on hom categories. -/
def forgetFullyFaithful (M N : LocalModule k) : ((forget k).mapFunctor M N).FullyFaithful :=
  M.holonomy.fullyFaithful N.holonomy

instance (M N : LocalModule k) : ((forget k).mapFunctor M N).Full :=
  (forgetFullyFaithful M N).full

instance (M N : LocalModule k) : ((forget k).mapFunctor M N).Faithful :=
  (forgetFullyFaithful M N).faithful

end LocalModule
end Algebra
end CatLib.TwoCategory.Gray
