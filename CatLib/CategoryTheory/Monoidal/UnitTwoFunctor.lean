/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:55:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitTransformations
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-! # Isomorphism of the strict 2-categories of monoidal categories

Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
Proposition 3.13. We prove both strict composites equal the identity, including
the action on 2-cells.
-/

@[expose] public section
noncomputable section
namespace CatLib.UnitPresentation
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe v u

/-- Changing the unit data leaves the underlying transformation unchanged. -/
def changeTwoFunctor (s t : UnitStyle) :
    StrictPseudofunctor (UnitPresentation.{v,u} s) (UnitPresentation.{v,u} t) :=
  StrictPseudofunctor.mk'' {
    obj := change t
    map := (changeFunctor s t).map
    map₂ a := ⟨a.t, a.tensor, a.unit⟩
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_id _ := rfl
    map₂_comp _ _ := rfl
    map₂_whisker_left _ _ _ _ := by
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    map₂_whisker_right _ _ := by
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl }

private theorem strict_ext {B C : Type*} [Bicategory B] [Bicategory C]
    {F G : StrictPseudofunctor B C} (h : F.toPrelaxFunctor = G.toPrelaxFunctor) : F = G := by
  obtain ⟨⟨⟨P, i, m, _, _, _, _, _⟩, _, hi⟩, _, hm⟩ := F
  obtain ⟨⟨⟨Q, j, n, _, _, _, _, _⟩, _, hj⟩, _, hn⟩ := G
  change P = Q at h
  subst Q
  have e : i = j := funext fun X => (hi X).trans (hj X).symm
  have d : @m = @n := by
    funext X Y Z f g
    exact (hm f g).trans (hn f g).symm
  subst j n
  rfl

variable {s t : UnitStyle}

private theorem prelax_ext {F G : PrelaxFunctor (UnitPresentation.{v,u} s)
    (UnitPresentation.{v,u} t)} (h : F.toPrefunctor = G.toPrefunctor)
    (h₂ : ∀ {X Y} {f g : X ⟶ Y} (a : f ⟶ g), HEq (F.map₂ a).t (G.map₂ a).t) : F = G := by
  obtain ⟨⟨P, m⟩, _, _⟩ := F
  obtain ⟨⟨Q, n⟩, _, _⟩ := G
  change P = Q at h
  subst Q
  have e : @m = @n := by
    funext X Y f g a
    exact Transformation.ext (eq_of_heq (h₂ a))
  subst n
  rfl

/-- Kock 3.13. In either order, the strict 2-functors are inverse on the nose. -/
theorem changeTwoFunctor_comp (s t : UnitStyle) :
    (changeTwoFunctor.{v,u} s t).comp (changeTwoFunctor t s) =
      StrictPseudofunctor.id (UnitPresentation.{v,u} s) := by
  apply strict_ext
  apply prelax_ext
  · exact congrArg Functor.toPrefunctor (changeFunctor_comp s t)
  · intros
    rfl

end CatLib.UnitPresentation
