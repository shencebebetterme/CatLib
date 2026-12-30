/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:18:54 +08:00
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-! # Compositors on hom categories

The compositor of a pseudofunctor is natural in each 1-cell. The resulting
isomorphisms compare the two ways to move a fixed leg through the functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

section Composition
variable {B D : Type*} [Bicategory B] [Bicategory D] (F : B ⥤ᵖ D) {X Y Z : B}

/-- Mapping a left whisker and left whiskering the image are naturally isomorphic. -/
def mapPrecomp (a : X ⟶ Y) (Z : B) :
    precomp Z a ⋙ F.mapFunctor X Z ≅ F.mapFunctor Y Z ⋙ precomp (F.obj Z) (F.map a) :=
  NatIso.ofComponents (fun f => F.mapComp a f) <| by
    intro f g η
    change F.map₂ (a ◁ η) ≫ (F.mapComp a g).hom =
      (F.mapComp a f).hom ≫ F.map a ◁ F.map₂ η
    rw [F.map₂_whisker_left]
    simp

/-- Mapping a right whisker and right whiskering the image are naturally isomorphic. -/
def mapPostcomp (X : B) (b : Y ⟶ Z) :
    postcomp X b ⋙ F.mapFunctor X Z ≅ F.mapFunctor X Y ⋙ postcomp (F.obj X) (F.map b) :=
  NatIso.ofComponents (fun f => F.mapComp f b) <| by
    intro f g η
    change F.map₂ (η ▷ b) ≫ (F.mapComp g b).hom =
      (F.mapComp f b).hom ≫ F.map₂ η ▷ F.map b
    rw [F.map₂_whisker_right]
    simp

end Composition

end CatLib.TwoCategory
