/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.PathSpace
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

@[expose] public section
/-! # Homotopy fibre products of simplicial sets -/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

variable {W X Y Z : SSet.{u}}

/-- The homotopy fibre product `X ×_Z Z^{Δ[1]} ×_Z Y` of two maps `f : X ⟶ Z` and `g : Y ⟶ Z`
of simplicial sets: the pullback of the end point map `Z^{Δ[1]} ⟶ Z × Z` along
`f × g : X × Y ⟶ Z × Z`. Its simplices are triples of a simplex `x` of `X`, a simplex `y` of
`Y` and a path in `Z` from `f x` to `g y`.

See more: lurie-classification-tft-cobordism-hypothesis p.28
See more: calaque-scheimbauer-infinity-n-cobordisms p.41
Convention: spaces are simplicial sets and a path is a map from the standard 1-simplex; the path starts at `f x` (vertex `0`) and ends at `g y` (vertex `1`); the construction is invariant under weak equivalences of `X`, `Y`, `Z` only when these are Kan complexes. -/
noncomputable def hoPullback (f : X ⟶ Z) (g : Y ⟶ Z) : SSet.{u} :=
  pullback (lift (fst X Y ≫ f) (snd X Y ≫ g)) (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1))

/-- The projection of the homotopy fibre product to `X`. -/
noncomputable def hoPullback.fst (f : X ⟶ Z) (g : Y ⟶ Z) : hoPullback f g ⟶ X :=
  pullback.fst _ _ ≫ CartesianMonoidalCategory.fst X Y

/-- The projection of the homotopy fibre product to `Y`. -/
noncomputable def hoPullback.snd (f : X ⟶ Z) (g : Y ⟶ Z) : hoPullback f g ⟶ Y :=
  pullback.fst _ _ ≫ CartesianMonoidalCategory.snd X Y

/-- The projection of the homotopy fibre product to the path space of `Z`. -/
noncomputable def hoPullback.path (f : X ⟶ Z) (g : Y ⟶ Z) : hoPullback f g ⟶ pathSpace Z :=
  pullback.snd _ _

/-- The comparison map of a commuting square `a ≫ f = b ≫ g` into the homotopy fibre product
of `f` and `g`: a simplex `w` goes to the triple of `a w`, `b w` and the constant path at
`f (a w) = g (b w)`. -/
noncomputable def hoPullback.lift {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : a ≫ f = b ≫ g) : W ⟶ hoPullback f g :=
  pullback.lift (CartesianMonoidalCategory.lift a b) (a ≫ f ≫ pathSpace.const Z) (by
    ext : 1
    · simp [pathSpace.const_ev]
    · simp [pathSpace.const_ev, w])

end HigherCat
