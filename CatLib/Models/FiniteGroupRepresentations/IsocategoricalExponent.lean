/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:50:02 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Isocategorical
public import CatLib.Models.FiniteGroupRepresentations.GroupAlgebra
public import CatLib.HopfAlgebra.Exponent.Triangular

/-! # The exponent of an isocategorical finite group -/

@[expose] public section
noncomputable section
namespace CatLib.Isocategorical
open CategoryTheory FiniteGroupRepresentations HopfExponent
set_option backward.isDefEq.respectTransparency false
variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H]

/-- Etingof–Gelaki, Example 4.9. -/
theorem exponent_eq (h : Isocategorical G H) : Monoid.exponent G = Monoid.exponent H := by
  obtain ⟨E,_,_,_⟩ := h
  let F := groupAlgebraFunctor ℂ G
  let : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
  let := F.asEquivalence.inverseMonoidal
  rw [← group_algebra ℂ G, ← group_algebra ℂ H]
  exact exponent_invariant ℂ (F.asEquivalence.inverse ⋙ E.functor ⋙ groupAlgebraFunctor ℂ H)

end CatLib.Isocategorical
