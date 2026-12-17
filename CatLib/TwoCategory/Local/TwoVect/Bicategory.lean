/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:38:25 +08:00
-/
module

public import CatLib.TwoCategory.Local.TwoVect.Basic
public import CatLib.TwoCategory.TwoVect.Module.Induced

/-! # The bicategory of braided module categories

In Davydov–Nikshych, Definition 4.2, the lineator of a braided functor
intertwines the two action automorphisms. The 2-cells are all module
natural transformations between such functors. We therefore use full
subcategories of the module-functor categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u w t

/-- A finite semisimple linear module category with a module braiding. -/
structure BraidedModCat (k : Type w) [Field k] (C : Type t) [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] where
  base : ModCat.{v,u} k C
  braiding : ModuleBraiding C base.carrier

namespace BraidedModCat
variable {k : Type w} [Field k] {C : Type t} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  {M N P : BraidedModCat.{v,u} k C}

/-- The action automorphism at the pair `(X,m)`. -/
def σ (M : BraidedModCat.{v,u} k C) (X : C) (m : M.base) : X ⊙ₗ m ⟶ X ⊙ₗ m :=
  M.braiding.val.hom.app (X,m)

/-- The commuting square (4.2), also (31) of Décoppet–Xu. -/
def preserves (M N : BraidedModCat.{v,u} k C) : ObjectProperty (M.base ⟶ N.base) :=
  fun F => ∀ (X : C) (m : M.base), N.σ X (F.obj.toFunctor.obj m) ≫ μₗ F.obj.toFunctor X m =
    μₗ F.obj.toFunctor X m ≫ F.obj.toFunctor.map (M.σ X m)

theorem preserves_id (M : BraidedModCat.{v,u} k C) : preserves M M (𝟙 M.base) := by
  intro X m
  change M.σ X m ≫ 𝟙 _ = 𝟙 _ ≫ M.σ X m
  rw [Category.id_comp, Category.comp_id]

theorem preserves_comp {F : M.base ⟶ N.base} {G : N.base ⟶ P.base}
    (hF : preserves M N F) (hG : preserves N P G) : preserves M P (F ≫ G) := by
  intro X m
  change P.σ X (G.obj.toFunctor.obj (F.obj.toFunctor.obj m)) ≫
      μₗ G.obj.toFunctor X (F.obj.toFunctor.obj m) ≫ G.obj.toFunctor.map (μₗ F.obj.toFunctor X m) =
    (μₗ G.obj.toFunctor X (F.obj.toFunctor.obj m) ≫ G.obj.toFunctor.map (μₗ F.obj.toFunctor X m)) ≫
      G.obj.toFunctor.map (F.obj.toFunctor.map (M.σ X m))
  rw [← Category.assoc, hG X, Category.assoc, ← Functor.map_comp, hF X,
    Functor.map_comp, Category.assoc]

instance : Quiver (BraidedModCat.{v,u} k C) where
  Hom M N := (preserves M N).FullSubcategory

/-- The 2-cells are precisely module transformations. The coherence
isomorphisms and all their equations are inherited from `ModCat`. -/
instance bicategory : Bicategory (BraidedModCat.{v,u} k C) where
  id M := ⟨𝟙 M.base, preserves_id M⟩
  comp F G := ⟨F.obj ≫ G.obj, preserves_comp F.property G.property⟩
  homCategory M N := inferInstanceAs (Category (preserves M N).FullSubcategory)
  whiskerLeft F _ _ t := ObjectProperty.homMk (F.obj ◁ t.hom)
  whiskerRight t G := ObjectProperty.homMk (t.hom ▷ G.obj)
  associator F G H := ObjectProperty.isoMk _ (α_ F.obj G.obj H.obj)
  leftUnitor F := ObjectProperty.isoMk _ (λ_ F.obj)
  rightUnitor F := ObjectProperty.isoMk _ (ρ_ F.obj)
  whiskerLeft_id F G := ObjectProperty.hom_ext _ (Bicategory.whiskerLeft_id F.obj G.obj)
  whiskerLeft_comp F _ _ _ t s := ObjectProperty.hom_ext _ (Bicategory.whiskerLeft_comp F.obj t.hom s.hom)
  id_whiskerLeft t := ObjectProperty.hom_ext _ (Bicategory.id_whiskerLeft t.hom)
  comp_whiskerLeft F G _ _ t := ObjectProperty.hom_ext _ (Bicategory.comp_whiskerLeft F.obj G.obj t.hom)
  id_whiskerRight F G := ObjectProperty.hom_ext _ (Bicategory.id_whiskerRight F.obj G.obj)
  comp_whiskerRight t s G := ObjectProperty.hom_ext _ (Bicategory.comp_whiskerRight t.hom s.hom G.obj)
  whiskerRight_id t := ObjectProperty.hom_ext _ (Bicategory.whiskerRight_id t.hom)
  whiskerRight_comp t F G := ObjectProperty.hom_ext _ (Bicategory.whiskerRight_comp t.hom F.obj G.obj)
  whisker_assoc F _ _ t G := ObjectProperty.hom_ext _
    (Bicategory.whisker_assoc F.obj t.hom G.obj)
  whisker_exchange t s := ObjectProperty.hom_ext _ (Bicategory.whisker_exchange t.hom s.hom)
  pentagon F G H I := ObjectProperty.hom_ext _ (Bicategory.pentagon F.obj G.obj H.obj I.obj)
  triangle F G := ObjectProperty.hom_ext _ (Bicategory.triangle F.obj G.obj)

/-- The strict forgetful homomorphism is fully faithful on each hom category. -/
def forget (k : Type w) [Field k] (C : Type t) [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] :
    StrictPseudofunctor (BraidedModCat.{v,u} k C) (ModCat.{v,u} k C) :=
  StrictPseudofunctor.mk' {
    obj := base
    map := fun F => F.obj
    map₂ := fun t => t.hom
    map₂_id := fun _ => rfl
    map₂_comp := fun _ _ => rfl
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
    map₂_whisker_left := by
      intros
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    map₂_whisker_right := by
      intros
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    map₂_left_unitor := by
      intros
      erw [eqToHom_refl, Category.id_comp]
      rfl
    map₂_right_unitor := by
      intros
      erw [eqToHom_refl, Category.id_comp]
      rfl
    map₂_associator := by
      intros
      erw [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl }

def forgetFullyFaithful (M N : BraidedModCat.{v,u} k C) :
    ((forget k C).toPseudofunctor.mapFunctor M N).FullyFaithful :=
  (preserves M N).fullyFaithfulι

end BraidedModCat
end CatLib.TwoCategory.TwoVect
