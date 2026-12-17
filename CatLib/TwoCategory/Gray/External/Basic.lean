/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:09:51 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Actions

/-! # External module 2-categories over Gray monoids

In the semistrict convention the action is cubical and its unit and
associativity laws are equalities of pseudofunctors. The bimodule
axiom compares the two composites on triples `((a,x),b)`, including
their action on 2-cells and comparison isomorphisms.

For the general motivation see Décoppet, *The Morita Theory of Fusion
2-Categories*, on module 2-categories and the regular action.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.External
open CategoryTheory Bicategory Bicategory.Prod
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {A B C D E M : Type*} [Bicategory A] [Bicategory B] [Bicategory C]
    [Bicategory D] [Bicategory E] [Bicategory M]

/-- Pair pseudofunctors into a product of possibly different bicategories. -/
def pair (F : A ⥤ᵖ B) (H : A ⥤ᵖ C) : A ⥤ᵖ B × C where
  obj X := (F.obj X, H.obj X)
  map f := (F.map f, H.map f)
  map₂ η := F.map₂ η ×ₘ H.map₂ η
  map₂_id f := Prod.ext (F.map₂_id f) (H.map₂_id f)
  map₂_comp η θ := Prod.ext (F.map₂_comp η θ) (H.map₂_comp η θ)
  mapId X := (F.mapId X).prod (H.mapId X)
  mapComp f g := (F.mapComp f g).prod (H.mapComp f g)
  map₂_whisker_left f _ _ η := Prod.ext (F.map₂_whisker_left f η)
    (H.map₂_whisker_left f η)
  map₂_whisker_right η h := Prod.ext (F.map₂_whisker_right η h)
    (H.map₂_whisker_right η h)
  map₂_associator f g h := Prod.ext (F.map₂_associator f g h)
    (H.map₂_associator f g h)
  map₂_left_unitor f := Prod.ext (F.map₂_left_unitor f) (H.map₂_left_unitor f)
  map₂_right_unitor f := Prod.ext (F.map₂_right_unitor f) (H.map₂_right_unitor f)

/-- Normality and cubicality for an external two-variable pseudofunctor. -/
structure Cubical (T : A × B ⥤ᵖ C) : Prop where
  /-- The action preserves identities strictly. -/
  normal (X : A × B) : IsIdentity (T.mapId X)
  /-- Trivial compositor when the earlier first input is an identity. -/
  fst {a d : A} {b c e : B} (f : b ⟶ c) (g : a ⟶ d) (h : c ⟶ e) :
    IsIdentity (T.mapComp (a := (a,b)) (b := (a,c)) (c := (d,e)) (𝟙 a,f) (g,h))
  /-- Trivial compositor when the later second input is an identity. -/
  snd {a c e : A} {b d : B} (f : a ⟶ c) (g : b ⟶ d) (h : c ⟶ e) :
    IsIdentity (T.mapComp (a := (a,b)) (b := (c,d)) (c := (e,d)) (f,g) (h,𝟙 d))

/-- First combine `a,b`, then combine the result with `c`. -/
def first (T : A × B ⥤ᵖ D) (F : D × C ⥤ᵖ E) : (A × B) × C ⥤ᵖ E :=
  (pair ((fst (A × B) C).toPseudofunctor.comp T) (snd (A × B) C).toPseudofunctor).comp F

/-- First combine `b,c`, then combine `a` with the result. -/
def last (F : A × D ⥤ᵖ E) (T : B × C ⥤ᵖ D) : (A × B) × C ⥤ᵖ E :=
  let P := (fst (A × B) C).toPseudofunctor
  (pair (P.comp (fst A B).toPseudofunctor)
    ((pair (P.comp (snd A B).toPseudofunctor) (snd (A × B) C).toPseudofunctor).comp T)).comp F

/-- A left module 2-category for the strict unit and associativity convention. -/
structure LeftAction [Strict A] (G : MonoidStructure A) (M : Type*) [Bicategory M]
    [Strict M] where
  /-- Action on objects and on both levels of morphisms. -/
  act : A × M ⥤ᵖ M
  /-- Cubical interchange. -/
  cubical : Cubical act
  /-- The law `(ab)x = a(bx)` as an equality of pseudofunctors. -/
  assoc : first G.tensor act = last act act
  /-- The unit acts by the identity. -/
  unit : (sectR G.unit M).toPseudofunctor.comp act = Pseudofunctor.id M

/-- A right module 2-category, with action `(x,b) ↦ xb`. -/
structure RightAction [Strict B] (H : MonoidStructure B) (M : Type*) [Bicategory M]
    [Strict M] where
  /-- Action pseudofunctor. -/
  act : M × B ⥤ᵖ M
  /-- Cubical interchange. -/
  cubical : Cubical act
  /-- The law `(xa)b = x(ab)` on the entire pseudofunctor. -/
  assoc : first act act = last act H.tensor
  /-- The unit acts by the identity. -/
  unit : (sectL M H.unit).toPseudofunctor.comp act = Pseudofunctor.id M

/-- A bimodule 2-category with commuting left and right actions. -/
structure Bimodule [Strict A] [Strict B] (G : MonoidStructure A) (H : MonoidStructure B)
    (M : Type*) [Bicategory M] [Strict M] where
  /-- Action of the first Gray monoid. -/
  left : LeftAction G M
  /-- Action of the second Gray monoid. -/
  right : RightAction H M
  /-- The mixed law `(ax)b = a(xb)`. -/
  commute : first left.act right.act = last left.act right.act

section
variable [Strict A] (G : MonoidStructure A)

/-- The tensor of a Gray monoid is cubical in the heterogeneous convention. -/
theorem tensorCubical : Cubical G.tensor :=
  ⟨G.cubical.normal, G.cubical.fst, G.cubical.snd⟩

/-- Left multiplication by objects of the Gray monoid. -/
def regularLeft : LeftAction G A := ⟨G.tensor, tensorCubical G, G.assoc, G.left⟩

/-- Right multiplication by objects of the Gray monoid. -/
def regularRight : RightAction G A := ⟨G.tensor, tensorCubical G, G.assoc, G.right⟩

/-- The regular bimodule, with mixed law the tensor associativity law. -/
def regular : Bimodule G G A := ⟨regularLeft G, regularRight G, G.assoc⟩

end

namespace Cubical
variable {T : A × B ⥤ᵖ C} (h : Cubical T)

/-- At a fixed second input, a cubical action induces a strict 2-functor. -/
def fixRight [Strict B] (Y : B) : StrictPseudofunctor A C := by
  let S := sectL A Y
  refine asStrict (S.toPseudofunctor.comp T) (fun X => ?_) (fun {X X' X''} f g => ?_)
  · have k : IsIdentity (S.mapId X) := ⟨_, S.mapId_eq_eqToIso X⟩
    exact (k.map T).trans (h.normal _)
  · have k : IsIdentity (λ_ (𝟙 Y)).symm := by
      rw [Strict.leftUnitor_eqToIso]
      exact ⟨(Strict.id_comp _).symm, rfl⟩
    have l : IsIdentity (S.mapComp f g) :=
      IsIdentity.prod (show IsIdentity (Iso.refl (f ≫ g)) from ⟨rfl, rfl⟩) k
    exact (l.map T).trans (h.snd f (𝟙 Y) g)

/-- At a fixed first input, a cubical action induces a strict 2-functor. -/
def fixLeft [Strict A] (X : A) : StrictPseudofunctor B C := by
  let S := sectR X B
  refine asStrict (S.toPseudofunctor.comp T) (fun Y => ?_) (fun {Y Y' Y''} f g => ?_)
  · have k : IsIdentity (S.mapId Y) := ⟨_, S.mapId_eq_eqToIso Y⟩
    exact (k.map T).trans (h.normal _)
  · have k : IsIdentity (ρ_ (𝟙 X)).symm := by
      rw [Strict.rightUnitor_eqToIso]
      exact ⟨(Strict.comp_id _).symm, rfl⟩
    have l : IsIdentity (S.mapComp f g) :=
      k.prod (show IsIdentity (Iso.refl (f ≫ g)) from ⟨rfl, rfl⟩)
    exact (l.map T).trans (h.fst f (𝟙 X) g)

end Cubical
end CatLib.TwoCategory.Gray.External
