/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.AlgebraicTopology.Quasicategory.Colimit
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

@[expose] public section
/-! # Beck–Chevalley fibrations -/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

variable {C X : SSet.{u}}

/-- A terminal object of an ∞-category `Q`: a vertex `v` such that, for every vertex `w`, the
mapping space `homSpace Q w v` of maps from `w` to `v` is contractible, in the form that its map
to the point is a trivial fibration. In a quasi-category this says that these mapping spaces are
weakly contractible: `CatLib.TwoCategory.isHomTerminal_iff_isWeakEquivalence`. They are also the vertices
`v` such that every boundary of a simplex in `Q` with the last vertex `v` extends to the simplex,
the terminal objects of Joyal: `InfinityCat.isStronglyFinal_iff_isHomTerminal`.

See more: standard textbooks
Convention: `Q` is any simplicial set; in the source's setting, a quasi-category, the mapping spaces are Kan complexes, and for these a trivial fibration to the point is the same as weak contractibility; for other `Q` the same condition is the default. -/
def IsHomTerminal (Q : SSet.{u}) (v : Q _⦋0⦌) : Prop :=
  ∀ w : Q _⦋0⦌, trivialFibrations (toUnit (homSpace Q w v))

end SSet
