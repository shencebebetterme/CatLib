/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:02:00 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Planar
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # Pasting and transporting ambidextrous adjunctions

In a non-strict bicategory two choices of dual strand can be compared
by an isomorphism carrying both cups and both caps to one another.
Computations of either planar trace are insensitive to this comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory

variable {B : Type*} [Bicategory B] {X Y Z : B} {f : X ⟶ Y} {g : Y ⟶ Z}
namespace Ambi

/-- Pivotal comparison of two choices of `f*`, intertwining all four bends. -/
structure Comparison (a b : Ambi f) where
  iso : a.star ≅ b.star
  cup : a.out.unit ≫ f ◁ iso.hom = b.out.unit
  cap : iso.hom ▷ f ≫ b.out.counit = a.out.counit
  cup' : a.back.unit ≫ iso.hom ▷ f = b.back.unit
  cap' : f ◁ iso.hom ≫ b.back.counit = a.back.counit

/-- The identity comparison makes no change to the bends. -/
def refl (a : Ambi f) : Comparison a a :=
  ⟨Iso.refl _, by simp, by simp, by simp, by simp⟩

theorem Comparison.left {a b : Ambi f} (c : Comparison a b) (u : f ⟶ f) :
    a.left u = b.left u := by
  rw [Ambi.left, Ambi.left, ← c.cup, ← c.cap', Category.assoc, whisker_exchange_assoc]

theorem Comparison.right {a b : Ambi f} (c : Comparison a b) (u : f ⟶ f) :
    a.right u = b.right u := by
  rw [Ambi.right, Ambi.right, ← c.cup', ← c.cap, Category.assoc, whisker_exchange_assoc]

/-- The identity strand has identity adjunctions. -/
def identity (X : B) : Ambi (𝟙 X) :=
  ⟨𝟙 X, Bicategory.Adjunction.id X, Bicategory.Adjunction.id X⟩

@[simp] theorem identity_left (u : 𝟙 X ⟶ 𝟙 X) : (identity X).left u = u := by
  simp only [left, identity, Bicategory.Adjunction.id]
  bicategory

variable (a : Ambi f) (b : Ambi g)

/-- Paste the chosen cups and caps, reversing the order of the adjoints. -/
def comp : Ambi (f ≫ g) := ⟨b.star ≫ a.star, a.out.comp b.out, b.back.comp a.back⟩

/-- Closing a two-strand composite carrying one coupon is iterated closure. -/
theorem comp_left (u : g ⟶ g) :
    (a.comp b).left (f ◁ u) = a.left ((ρ_ f).inv ≫ f ◁ b.left u ≫ (ρ_ f).hom) := by
  simp only [left, comp, Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
    Bicategory.Adjunction.compCounit]
  bicategory

/-- Closing in the other direction starts at the other end of the composite. -/
theorem comp_right (u : f ⟶ f) :
    (a.comp b).right (u ▷ g) = b.right ((λ_ g).inv ≫ a.right u ▷ g ≫ (λ_ g).hom) := by
  simp only [right, comp, Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
    Bicategory.Adjunction.compCounit]
  bicategory

variable {C : Type*} [Bicategory C] (F : B ⥤ᵖ C)

/-- Apply a pseudofunctor to both adjunctions on the strand. -/
def map : Ambi (F.map f) :=
  ⟨F.map a.star, F.mapAdjunction a.out, F.mapAdjunction a.back⟩

/-- Pseudofunctors preserve the closed strand up to their identity comparison. -/
theorem map_left (u : f ⟶ f) :
    (a.map F).left (F.map₂ u) =
      (F.mapId X).inv ≫ F.map₂ (a.left u) ≫ (F.mapId X).hom := by
  simp only [left, map, Pseudofunctor.mapAdjunction, F.map₂_comp, F.map₂_whisker_right,
    Category.assoc]

theorem map_right (u : f ⟶ f) :
    (a.map F).right (F.map₂ u) =
      (F.mapId Y).inv ≫ F.map₂ (a.right u) ≫ (F.mapId Y).hom := by
  simp only [right, map, Pseudofunctor.mapAdjunction, F.map₂_comp, F.map₂_whisker_left,
    Category.assoc]

end Ambi

/-- Horizontal compatibility of the planar data up to comparison of
ambidextrous adjunctions. This relaxes strict equalities in DR C3. -/
structure Compatible (P : Planar B) where
  flip {X Y : B} (f : X ⟶ Y) : (P.dual (P.dual f).star).Comparison (P.dual f).flip
  identity (X : B) : (P.dual (𝟙 X)).Comparison (.identity X)
  comp {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (P.dual (f ≫ g)).Comparison ((P.dual f).comp (P.dual g))

namespace Compatible
variable {P : Planar B} (c : Compatible P)
include c in
/-- Reversing a closed strand exchanges the two planar traces. -/
theorem rotate (u : f ⟶ f) :
    (P.dual (P.dual f).star).left (P.mate u) = (P.dual f).right u := by
  rw [(c.flip f).left]
  change ((P.dual f).back.unit ≫ P.mate u ▷ f ≫ (P.dual f).out.counit) = _
  rw [reassoc_of% (P.reverse_cup u)]
  rfl

end Compatible
end CatLib.TwoCategory.StateSum
