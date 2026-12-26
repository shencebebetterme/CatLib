/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.HoPullbackFibrationFst
public import CatLib.HigherCategory.LoopingPath
public import CatLib.HigherCategory.NerveEquivalence
public import CatLib.HigherCategory.VertexPower
public import CatLib.HigherCategory.Infinity.Filtered.ColimitComparison
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Order.Fin.Basic

@[expose] public section
/-! # Weak equivalences of Kan complexes detected on loops -/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

variable {X Y Z : SSet.{u}}

variable [SSet.KanComplex X] [SSet.KanComplex Y]

omit [SSet.KanComplex X] [SSet.KanComplex Y] in
/-- A Kan fibration is a left fibration. -/
theorem leftFibrations_of_fibration (p : X ⟶ Y) [hp : Fibration p] : SSet.leftFibrations p := by
  rintro _ _ _ ⟨i, hi⟩
  rw [HomotopicalAlgebra.fibration_iff] at hp
  exact hp _ (by simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]; exact ⟨_, ⟨i⟩⟩)

end HigherCat

end
