/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:09:05 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Actions

/-! # Images of commuting squares under pseudofunctors

A commuting square of 1-cells maps to a 2-cell between the composites
of the images. Under composition this construction simplifies whenever
one pair of compositors is trivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

variable {A B C : Type*} [Bicategory A] [Bicategory B] [Bicategory C]
    {a b c d : A} (F : A ⥤ᵖ B) (T : B ⥤ᵖ C)
    {f : a ⟶ b} {g : b ⟶ d} {h : a ⟶ c} {i : c ⟶ d} (p : f ≫ g = h ≫ i)

/-- The square obtained by comparing the two factorizations of a 1-cell. -/
def mapSquare : F.map f ≫ F.map g ⟶ F.map h ≫ F.map i :=
  (F.mapComp f g).inv ≫ eqToHom (congrArg F.map p) ≫ (F.mapComp h i).hom

theorem mapSquare_congr {F H : A ⥤ᵖ B} (e : F = H) (p : f ≫ g = h ≫ i) :
    HEq (mapSquare F p) (mapSquare H p) := by
  subst H
  rfl

theorem mapSquare_comp :
    mapSquare (F.comp T) p =
      (T.mapComp (F.map f) (F.map g)).inv ≫ T.map₂ (mapSquare F p) ≫
        (T.mapComp (F.map h) (F.map i)).hom := by
  simp only [mapSquare, Pseudofunctor.comp_mapComp, Iso.trans_inv, Iso.trans_hom,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    PrelaxFunctor.map₂_eqToHom, Category.assoc]

/-- If the inner pseudofunctor preserves both factorizations strictly, the image is
the square of the outer pseudofunctor on the four resulting edges. -/
theorem mapSquare_comp_of_inner
    (m : IsIdentity (F.mapComp f g)) (n : IsIdentity (F.mapComp h i))
    {f' : F.obj a ⟶ F.obj b} {g' : F.obj b ⟶ F.obj d}
    {h' : F.obj a ⟶ F.obj c} {i' : F.obj c ⟶ F.obj d}
    (ef : F.map f = f') (eg : F.map g = g') (eh : F.map h = h') (ei : F.map i = i')
    (q : f' ≫ g' = h' ≫ i') :
    HEq (mapSquare (F.comp T) p) (mapSquare T q) := by
  subst f' g' h' i'
  rw [mapSquare_comp]
  apply heq_of_eq
  simp only [mapSquare, m.choose_spec, n.choose_spec, eqToIso.hom, eqToIso.inv,
    eqToHom_trans, PrelaxFunctor.map₂_eqToHom]

private theorem trimIso {D : Type*} [Category* D] {w x y z : D}
    (u : w ≅ x) (v : y ≅ z) (m : IsIdentity u) (n : IsIdentity v) (t : w ⟶ y) :
    HEq (u.inv ≫ t ≫ v.hom) t := by
  obtain ⟨rfl, rfl⟩ := m
  obtain ⟨rfl, rfl⟩ := n
  simp

/-- If the outer compositors are identities, only the mapped 2-cell remains. -/
theorem mapSquare_comp_of_outer
    (m : IsIdentity (T.mapComp (F.map f) (F.map g)))
    (n : IsIdentity (T.mapComp (F.map h) (F.map i))) :
    HEq (mapSquare (F.comp T) p) (T.map₂ (mapSquare F p)) := by
  rw [mapSquare_comp]
  exact trimIso _ _ m n _

/-- The product square is computed componentwise. -/
theorem mapSquare_pair (H : A ⥤ᵖ B) :
    mapSquare (pair F H) p = mapSquare F p ×ₘ mapSquare H p := by
  have e : eqToHom (congrArg (pair F H).map p) =
      eqToHom (congrArg F.map p) ×ₘ eqToHom (congrArg H.map p) := by
    generalize f ≫ g = x, h ≫ i = y at p ⊢
    cases p
    rfl
  unfold mapSquare
  rw [e]
  rfl

/-- A functor in the product presentation whose components are strict preserves
composition on a given pair as soon as both compositors are identities. -/
theorem pair_isIdentity {H : A ⥤ᵖ B} (m : IsIdentity (F.mapComp f g))
    (n : IsIdentity (H.mapComp f g)) : IsIdentity ((pair F H).mapComp f g) :=
  m.prod n

theorem comp_isIdentity (m : IsIdentity (F.mapComp f g))
    (n : IsIdentity (T.mapComp (F.map f) (F.map g))) :
    IsIdentity ((F.comp T).mapComp f g) :=
  (m.map T).trans n

end CatLib.TwoCategory.Gray
