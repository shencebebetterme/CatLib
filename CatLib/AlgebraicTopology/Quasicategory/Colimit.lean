/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

@[expose] public section
universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

namespace SSet

/-- An initial object of an ∞-category `Q`: a vertex `v` such that, for every vertex `w`, the mapping
space `homSpace Q v w` is contractible, in the form that its map to the point is a trivial
fibration. In a quasicategory these are the vertices out of which all mapping spaces are weakly
contractible: `CatLib.TwoCategory.isHomInitial_iff_isWeakEquivalence`. Equivalently, every map
`∂Δ[n] ⟶ Q` with first vertex `v`, for `n ≥ 1`, extends to `Δ[n]`
(`InfinityCat.isHomInitial_iff_isStronglyInitial`), and in the nerve of a category they are the
initial objects (`SSet.isHomInitial_nerve_iff_isInitial`).

Convention: `Q` is any simplicial set; the source's ∞-categories are the quasi-categories among them, where `homSpace Q v w` is the Kan complex `Map_Q(v, w)` and a trivial fibration to the point is weak contractibility; for other `Q` the same condition is the default. -/
def IsHomInitial (Q : SSet.{u}) (v : Q _⦋0⦌) : Prop :=
  ∀ w : Q _⦋0⦌, trivialFibrations (toUnit (homSpace Q v w))

end SSet
