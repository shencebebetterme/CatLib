/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:02:23 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Cell

/-! # The strict 2-category of right modules in a Gray monoid

Objects carry a right action, arrows are strong module maps, and
2-cells are module transformations. This constructs the 2-category
in Décoppet–Xu, Lemma 1.3.5 (https://arxiv.org/abs/2307.02843).
Strictness is a consequence of the underlying 2-cell equations.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Algebra
variable {A : B} {S : Algebra G A}
open RightModule

/-- A right module with its underlying object bundled. -/
structure Module (S : Algebra G A) where
  /-- Underlying object of the Gray monoid. -/
  obj : B
  /-- Associative and unital right action. -/
  action : S.RightModule obj

namespace Module

instance cat : CategoryStruct S.Module where
  Hom X Y := X.action.Map Y.action
  id X := X.action.id
  comp F H := F.comp H

instance homCat (X Y : S.Module) : Category (X ⟶ Y) :=
  RightModule.mapCategory

/-- The 2-category of modules with ambient whiskerings and constraints. -/
instance bicategory : Bicategory S.Module where
  toCategoryStruct := cat
  homCategory := homCat
  whiskerLeft {_ _ _} f {_ _} u := Cell.left f u
  whiskerRight {_ _ _} {_ _} u f := Cell.right u f
  associator f g h := Cell.associator f g h
  leftUnitor f := Cell.leftUnitor f
  rightUnitor f := Cell.rightUnitor f
  whiskerLeft_id f g := Cell.ext (whiskerLeft_id f.hom g.hom)
  whiskerLeft_comp f _ _ _ u v := Cell.ext (whiskerLeft_comp f.hom (Cell.cell u) (Cell.cell v))
  id_whiskerLeft u := Cell.ext (id_whiskerLeft (Cell.cell u))
  comp_whiskerLeft f g _ _ u := Cell.ext (comp_whiskerLeft f.hom g.hom (Cell.cell u))
  id_whiskerRight f g := Cell.ext (id_whiskerRight f.hom g.hom)
  comp_whiskerRight u v f := Cell.ext (comp_whiskerRight (Cell.cell u) (Cell.cell v) f.hom)
  whiskerRight_id u := Cell.ext (whiskerRight_id (Cell.cell u))
  whiskerRight_comp u f g := Cell.ext (whiskerRight_comp (Cell.cell u) f.hom g.hom)
  whisker_assoc f _ _ u g := Cell.ext (whisker_assoc f.hom (Cell.cell u) g.hom)
  whisker_exchange u v := Cell.ext (whisker_exchange (Cell.cell u) (Cell.cell v))
  pentagon f g h i := Cell.ext (Bicategory.pentagon f.hom g.hom h.hom i.hom)
  triangle f g := Cell.ext (Bicategory.triangle f.hom g.hom)

/-- Equality of the 1-cells follows when a module isomorphism is
the identity transport on the underlying 1-cells. -/
theorem reflect_identity {X Y : B} {M : S.RightModule X} {N : S.RightModule Y}
    {F H : M.Map N} (u : F ≅ H) (p : F.hom = H.hom) (q : u.hom.cell = eqToHom p) :
    IsIdentity u := by
  cases F with
  | mk f a af uf =>
    cases H with
    | mk g b bg vg =>
      change f = g at p
      subst g
      have k := u.hom.comm
      rw [q, eqToHom_refl, whiskerLeft_id, (G.tensoringRight A).map₂_id,
        id_whiskerRight, Category.id_comp] at k
      have ab : b = a := Iso.ext (k.trans (Category.comp_id a.hom))
      subst b
      exact ⟨rfl, Iso.ext (Cell.ext q)⟩

theorem left {X Y : S.Module} (f : X ⟶ Y) : IsIdentity (λ_ f) :=
  reflect_identity (Cell.leftUnitor f) (Strict.id_comp f.hom)
    (congrArg Iso.hom (Strict.leftUnitor_eqToIso f.hom))

theorem right {X Y : S.Module} (f : X ⟶ Y) : IsIdentity (ρ_ f) :=
  reflect_identity (Cell.rightUnitor f) (Strict.comp_id f.hom)
    (congrArg Iso.hom (Strict.rightUnitor_eqToIso f.hom))

theorem assoc {W X Y Z : S.Module} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    IsIdentity (α_ f g h) :=
  reflect_identity (Cell.associator f g h) (Strict.assoc f.hom g.hom h.hom)
    (congrArg Iso.hom (Strict.associator_eqToIso f.hom g.hom h.hom))

/-- The module bicategory inherits strictness of the ambient bicategory. -/
instance strict : Strict S.Module where
  id_comp f := (left f).choose
  comp_id f := (right f).choose
  assoc f g h := (assoc f g h).choose
  leftUnitor_eqToIso f := (left f).choose_spec
  rightUnitor_eqToIso f := (right f).choose_spec
  associator_eqToIso f g h := (assoc f g h).choose_spec

/-- Forgetting a right action is a strict 2-functor. -/
def forget (S : Algebra G A) : StrictPseudofunctor S.Module B :=
  StrictPseudofunctor.mk'' {
    obj X := X.obj
    map f := f.hom
    map₂ u := (Cell.cell u)
    map₂_id _ := rfl
    map₂_comp _ _ := rfl
    map₂_whisker_left _ _ _ _ := by rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
    map₂_whisker_right _ _ := by rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl }

instance (X Y : S.Module) : ((forget S).mapFunctor X Y).Faithful :=
  inferInstanceAs (RightModule.forget X.action Y.action).Faithful

end Module
end Algebra
end CatLib.TwoCategory.Gray
