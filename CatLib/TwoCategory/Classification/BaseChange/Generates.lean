/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Strict 2-functors that are equivalences on the 1-morphisms between generating objects.
-/
public import CatLib.CategoryTheory.Bicategory.CoveredEquivalence
public import CatLib.TwoCategory.WeakEquivalence.Biessential

@[expose] public section
/-!
# Equivalences on generating objects

A strict linear 2-functor that is an equivalence on the categories of 1-morphisms between the
objects of a generating family is an equivalence on all categories of 1-morphisms.

* `CatLib.HigherCategory.MultifusionClassification.isEquivalence_map_of_generates`
-/

universe w u

open CategoryTheory Bicategory CatLib.TwoCategory Limits CatLib.TwoCategory.WeakEquivalence

namespace CatLib.HigherCategory.MultifusionClassification

variable {k : Type w} [Field k]

/-- The 2-morphisms of a linear 2-category are added compatibly with whiskering. -/
theorem locallyPreadditive (B : LinearTwoCat.{w, u} k) : LocallyPreadditive B where
  whiskerLeft_add := CatLib.TwoCategory.LocallyAdditive.whiskerLeft_add
  add_whiskerRight := CatLib.TwoCategory.LocallyAdditive.add_whiskerRight

/-- A strict 2-functor that is an equivalence on the 1-morphisms between generating objects is one
on all 1-morphisms. -/
theorem isEquivalence_map_of_generates {B C : LinearTwoCat.{w, u} k} {f : B → C}
    (Φ : LinearTwoFun B C f) {α : Sort*} {p : α → B} (hp : B.Generates p)
    (hB : ∀ x y : B, HasFiniteBiproducts (x ⟶ y) ∧ IsIdempotentComplete (x ⟶ y))
    (h : ∀ a b, (Φ.map (p a) (p b)).IsEquivalence) (x y : B) : (Φ.map x y).IsEquivalence := by
  let F := toPseudofunctor Φ
  have (a b : B) : (F.mapFunctor a b).Additive := (Φ.linear a b).1
  have := locallyPreadditive B
  have := locallyPreadditive C
  have (x y : B) := (hB x y).1
  have (x y : B) := (hB x y).2
  have h' (b : α) : (F.mapFunctor x (p b)).IsEquivalence := by
    obtain ⟨n, a, _, _, _, _, hx⟩ := hp x
    have (i : Fin n) : (F.mapFunctor (p (a i)) (p b)).IsEquivalence := h (a i) b
    exact F.isEquivalence_mapFunctor_left hx
  obtain ⟨n, a, _, _, _, _, hy⟩ := hp y
  have (i : Fin n) := h' (a i)
  exact F.isEquivalence_mapFunctor_right hy

end CatLib.HigherCategory.MultifusionClassification
