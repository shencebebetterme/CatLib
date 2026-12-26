/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Cobordism.Descent.KanExtension
public import CatLib.HigherCategory.Cobordism.Bisimplicial.Diagonal
public import CatLib.HigherCategory.Cobordism.Bisimplicial.Vertices
public import CatLib.HigherCategory.HoPullbackFibrationFst
public import CatLib.HigherCategory.MappingSpace.Yoneda

@[expose] public section
/-! # Fibres of diagonals and homotopy fibres -/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex baseChange.map)

namespace CobordismProgram.Descent

open HigherCat

variable {R B P X : SSet.{u}}

/-- Base change along a Kan fibration carries anodyne extensions to weak homotopy equivalences. -/
theorem isWeakEquivalence_map_of_anodyne {B : SSet.{u}} {Q : SSet.{u}} (t : Q ⟶ B) [Fibration t]
    {π : P ⟶ B} {π' : X ⟶ B} (i : X ⟶ P) (h : i ≫ π = π') (hi : SSet.anodyneExtensions i) :
    IsWeakEquivalence (baseChange.map t i h) := by
  have : Mono i := CatLib.FusionCategory.mono_of_anodyneExtensions hi
  refine (isWeakEquivalence_of_bijective _ (swap_bijective t π)).of_comp_right ?_
  rw [show baseChange.map t i h ≫ swap t π = swap t π' ≫ reindex i h t from rfl]
  exact (isWeakEquivalence_of_bijective _ (swap_bijective t π')).comp
    ((isSharp_of_fibration t).isWeakEquivalence_reindex_of_anodyne i h hi)

end CobordismProgram.Descent
