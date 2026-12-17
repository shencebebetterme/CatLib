/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:26 +08:00
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-! # Subquotients, projective covers and injective hulls -/

@[expose] public section

namespace CatLib

open CategoryTheory CategoryTheory.Limits

variable {C D : Type*} [Category* C] [Category* D]

/-- An object `X` is a subquotient of `Y` when a subobject of `Y` admits an epimorphism onto `X`. -/
def IsSubquotientOf (X Y : C) : Prop :=
  ∃ (S : C) (i : S ⟶ Y) (p : S ⟶ X), Mono i ∧ Epi p

/-- The identity maps exhibit `X` as its own subquotient. -/
theorem IsSubquotientOf.refl (X : C) : IsSubquotientOf X X :=
  ⟨X, 𝟙 X, 𝟙 X, inferInstance, inferInstance⟩

/-- EGNO's image of `F` consists of the subquotients of the objects `F.obj X`.
Its full subcategory is the image used in Definition 1.8.18. -/
def subquotientImage (F : C ⥤ D) : ObjectProperty D :=
  fun Y ↦ ∃ X, IsSubquotientOf Y (F.obj X)

/-- In corrected Definition 1.8.3, every target object occurs as a subquotient of an image. -/
def IsDominant (F : C ⥤ D) : Prop := ∀ Y, subquotientImage F Y

/-- A projective cover is an epimorphism `p : P ⟶ X` from a projective object through
which every projective epimorphism onto `X` factors by an epimorphism. -/
structure IsProjectiveCover {P X : C} (p : P ⟶ X) : Prop where
  projective : Projective P
  epi : Epi p
  factors : ∀ {Q : C} (q : Q ⟶ X), Projective Q → Epi q →
    ∃ f : Q ⟶ P, Epi f ∧ f ≫ p = q

/-- An injective hull embeds `X` into an injective object `I`. Every embedding of
`X` into another injective object extends along `i` to a monomorphism from `I`. -/
structure IsInjectiveHull {X I : C} (i : X ⟶ I) : Prop where
  injective : Injective I
  mono : Mono i
  factors : ∀ {J : C} (j : X ⟶ J), Injective J → Mono j →
    ∃ f : I ⟶ J, Mono f ∧ i ≫ f = j

section

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The biproduct comparison of an additive functor intertwines the maps on each
summand, giving the naturality square in Proposition 1.2.4. -/
theorem mapBiprod_naturality [Preadditive C] [Preadditive D] [HasBinaryBiproducts C]
    [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive] {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    F.map (biprod.map f g) ≫ (F.mapBiprod X' Y').hom =
      (F.mapBiprod X Y).hom ≫ biprod.map (F.map f) (F.map g) := by
  apply biprod.hom_ext
  · simp only [Functor.mapBiprod_hom, Category.assoc, biprod.map_fst, biprod.lift_fst,
      biprod.lift_fst_assoc, ← F.map_comp]
  · simp only [Functor.mapBiprod_hom, Category.assoc, biprod.map_snd, biprod.lift_snd,
      biprod.lift_snd_assoc, ← F.map_comp]

end

end CatLib
