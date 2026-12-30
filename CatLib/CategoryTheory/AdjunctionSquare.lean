/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:12:17 +08:00
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Yoneda

/-! # Comparing right adjoints across a square of functors

A commuting square with one horizontal equivalence and one fully
faithful horizontal functor identifies the right adjoints on all
objects in the lower horizontal image.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {F : A ⥤ B} {G : C ⥤ D} {I : B ⥤ A} {J : D ⥤ C}
  (a : F ⊣ I) (b : G ⊣ J) (E : A ⥤ C) (T : B ⥤ D)
  [E.IsEquivalence] [T.Full] [T.Faithful]

/-- The transpose of the transported counit is an isomorphism. -/
theorem isIso_rightAdjointComparison (w : E ⋙ G ≅ F ⋙ T)
    {X : B} {Y : D} (r : T.obj X ≅ Y) :
    IsIso (b.homEquiv (E.obj (I.obj X)) Y
      (w.hom.app _ ≫ T.map (a.counit.app X) ≫ r.hom)) := by
  apply isIso_of_yoneda_map_bijective
  intro Z
  let W := E.objPreimage Z
  let e : E.obj W ≅ Z := E.objObjPreimageIso Z
  let p : (W ⟶ I.obj X) ≃ (Z ⟶ E.obj (I.obj X)) :=
    (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.trans (e.homCongr (Iso.refl _))
  let q : (W ⟶ I.obj X) ≃ (Z ⟶ J.obj Y) :=
    (a.homEquiv W X).symm.trans <|
      (Functor.FullyFaithful.ofFullyFaithful T).homEquiv.trans <|
        ((((w.app W).symm ≪≫ G.mapIso e).homCongr r).trans (b.homEquiv Z Y))
  refine (Function.Bijective.of_comp_iff _ p.bijective).mp ?_
  refine (congrArg Function.Bijective (show (⇑q) = _ from ?_)).mp q.bijective
  funext v
  apply (b.homEquiv Z Y).symm.injective
  change (b.homEquiv Z Y).symm ((b.homEquiv Z Y) _) =
    (b.homEquiv Z Y).symm (p v ≫ (b.homEquiv _ _) _)
  rw [Equiv.symm_apply_apply,← b.homEquiv_naturality_left,Equiv.symm_apply_apply]
  change (G.map e.inv ≫ w.hom.app W) ≫ T.map (F.map v ≫ a.counit.app X) ≫ r.hom =
    G.map (e.inv ≫ E.map v ≫ 𝟙 _) ≫ w.hom.app _ ≫ T.map _ ≫ r.hom
  have h : G.map (E.map v) ≫ w.hom.app _ = w.hom.app _ ≫ T.map (F.map v) := w.hom.naturality v
  rw [comp_id,G.map_comp,T.map_comp,assoc,assoc,assoc,← assoc (G.map (E.map v)),h,assoc]

end CatLib
