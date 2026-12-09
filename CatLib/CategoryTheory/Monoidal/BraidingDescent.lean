/-
Copyright (c) 2020 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Descending a braiding along epimorphic tensorators

The cancellation proof of Mathlib's `BraidedCategory.ofFaithful` also works for
a faithful lax monoidal functor when its tensorators and their whiskerings are epi.
-/

@[expose] public section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Category

/-- A family of crossings descends to a braiding if `F(c̄) ∘ μ = μ ∘ c` and
the tensorators are epimorphisms even after whiskering with an image object. -/
@[instance_reducible]
def braidingOfEpiTensorators {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.LaxMonoidal] [F.Faithful] [∀ X Y, Epi (μ F X Y)]
    [∀ X Y Z, Epi (μ F X Y ▷ F.obj Z)] [∀ X Y Z, Epi (F.obj X ◁ μ F Y Z)]
    (β : ∀ X Y : C, X ⊗ Y ≅ Y ⊗ X)
    (w : ∀ X Y, μ F X Y ≫ F.map (β X Y).hom = (β_ _ _).hom ≫ μ F Y X) :
    BraidedCategory C where
  braiding := β
  braiding_naturality_left := by
    intro X Y f Z
    apply F.map_injective
    refine (cancel_epi (μ F X Z)).1 ?_
    rw [Functor.map_comp, ← μ_natural_left_assoc, w, Functor.map_comp,
      reassoc_of% w, braiding_naturality_left_assoc, μ_natural_right]
  braiding_naturality_right := by
    intro X Y Z f
    apply F.map_injective
    refine (cancel_epi (μ F X Y)).1 ?_
    rw [Functor.map_comp, ← μ_natural_right_assoc, w, Functor.map_comp,
      reassoc_of% w, braiding_naturality_right_assoc, μ_natural_left]
  hexagon_forward := by
    intro X Y Z
    apply F.map_injective
    refine (cancel_epi (μ F (X ⊗ Y) Z)).1 ?_
    refine (cancel_epi (μ F X Y ▷ F.obj Z)).1 ?_
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, ←
      μ_natural_left_assoc, ← comp_whiskerRight_assoc, w,
      comp_whiskerRight_assoc, Functor.LaxMonoidal.associativity_assoc,
      Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right, ←
      whiskerLeft_comp_assoc, w, whiskerLeft_comp_assoc,
      reassoc_of% w, braiding_naturality_right_assoc,
      Functor.LaxMonoidal.associativity, hexagon_forward_assoc]
  hexagon_reverse := by
    intro X Y Z
    apply F.map_injective
    refine (cancel_epi (μ F X (Y ⊗ Z))).1 ?_
    refine (cancel_epi (F.obj X ◁ μ F Y Z)).1 ?_
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, ←
      μ_natural_right_assoc, ← whiskerLeft_comp_assoc, w,
      whiskerLeft_comp_assoc, Functor.LaxMonoidal.associativity_inv_assoc,
      Functor.LaxMonoidal.associativity_inv_assoc, ← μ_natural_left,
      ← comp_whiskerRight_assoc, w, comp_whiskerRight_assoc, reassoc_of% w,
      braiding_naturality_left_assoc, Functor.LaxMonoidal.associativity_inv, hexagon_reverse_assoc]

end CatLib
