/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

@[expose] public section
/-! # Trivial fibrations to the point, and mapping spaces of the nerve of a preorder -/

universe u

namespace SSet

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

/-- A constant map sends every vertex to its value. -/
theorem const_app_vertex {Z Y : SSet.{u}} (y : Y _⦋0⦌) (z : Z _⦋0⦌) :
    (const y : Z ⟶ Y).app _ z = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (Opposite.op ⦋0⦌) from
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
  simp

end SSet
