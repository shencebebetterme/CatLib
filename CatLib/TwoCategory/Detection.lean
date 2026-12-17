/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:34:17 +08:00
-/
module

public import CatLib.TwoCategory.Generator
public import CatLib.TwoCategory.Condensation.Splitting
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly

/-! # Detecting 2-cells from a generator

The underlying functor of the comparison at a generator sends an arrow
to postcomposition on maps out of the generator. It is faithful on
2-cells, and in balanced hom categories it reflects invertibility.
Both statements have versions with arrows into the generator.
-/

@[expose] public section
namespace CatLib.TwoCategory.Generates
open CategoryTheory Bicategory
variable {B : Type*} [Bicategory B] {G X Y : B} (h : Generates G)
include h

/-- A 2-cell is determined by precomposition with all arrows from a generator. -/
theorem hom_ext {f g : X ⟶ Y} {u v : f ⟶ g}
    (w : ∀ a : G ⟶ X, a ◁ u = a ◁ v) : u = v := by
  obtain ⟨_, _, ⟨p⟩, ⟨c⟩⟩ := h X
  apply c.whiskerLeft_injective
  apply p.toCoproductCocone.hom_ext
  intro i
  rw [comp_whiskerLeft_symm, comp_whiskerLeft_symm, w]

/-- Dual detection by arrows into a generator. -/
theorem cohom_ext {f g : X ⟶ Y} {u v : f ⟶ g}
    (w : ∀ a : Y ⟶ G, u ▷ a = v ▷ a) : u = v := by
  obtain ⟨_, _, ⟨p⟩, ⟨c⟩⟩ := h Y
  apply c.whiskerRight_injective
  apply p.toProductCone.hom_ext
  intro i
  rw [whiskerRight_comp_symm, whiskerRight_comp_symm, w]

/-- The comparison with functors on representables is locally faithful. -/
theorem faithful (X Y : B) : (postcomposing G X Y).Faithful where
  map_injective e := h.hom_ext (fun a => NatTrans.congr_app e a)

/-- The contravariant comparison is also locally faithful. -/
theorem cofaithful (X Y : B) : (precomposing X Y G).Faithful where
  map_injective e := h.cohom_ext (fun a => NatTrans.congr_app e a)

/-- The full family of incoming arrows gives a jointly faithful family of functors. -/
theorem jointlyFaithful (X Y : B) :
    JointlyFaithful (fun a : G ⟶ X => precomp Y a) :=
  ⟨fun w => h.hom_ext w⟩

/-- The corresponding family for maps into the generator. -/
theorem jointlyFaithful_op (X Y : B) :
    JointlyFaithful (fun a : Y ⟶ G => postcomp X a) :=
  ⟨fun w => h.cohom_ext w⟩

variable [Balanced (X ⟶ Y)] {f g : X ⟶ Y}

/-- In particular for abelian hom categories, invertibility is detected
at every incoming arrow from the generator. -/
theorem isIso_iff_whiskerLeft (u : f ⟶ g) : IsIso u ↔ ∀ a : G ⟶ X, IsIso (a ◁ u) :=
  (h.jointlyFaithful X Y).jointlyReflectsIsomorphisms.isIso_iff u

/-- Outgoing arrows to the generator also suffice. -/
theorem isIso_iff_whiskerRight (u : f ⟶ g) : IsIso u ↔ ∀ a : Y ⟶ G, IsIso (u ▷ a) :=
  (h.jointlyFaithful_op X Y).jointlyReflectsIsomorphisms.isIso_iff u

end CatLib.TwoCategory.Generates
