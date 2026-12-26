/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.PositiveDimensions
public import CatLib.Modular.Orthogonality
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
open CatLib
/-! # Dimensions of simple objects in a category with positive dimensions -/

open CategoryTheory MonoidalCategory Limits

namespace CatLib.FusionCategory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]

namespace HasPositiveDimensions

section Pivotal

variable [PivotalStructure C]

/-- The dimension of a simple object as a positive real number. -/
theorem exists_qdim_eq (h : HasPositiveDimensions C) (X : C) [Simple X] :
    ∃ r : ℝ, 0 < r ∧ qdim ℂ X = r := by
  obtain ⟨r, hr, he⟩ := h X inferInstance
  exact ⟨r, hr, HasScalarEnd.endScalar_eq_iff.2 he⟩

/-- A simple object whose dimension squares to one has dimension one. -/
theorem qdim_eq_one_of_sq (h : HasPositiveDimensions C) (X : C) [Simple X]
    (hX : qdim ℂ X ^ 2 = 1) : qdim ℂ X = 1 := by
  obtain ⟨r, hr, he⟩ := h.exists_qdim_eq X
  rw [he] at hX ⊢
  have : r ^ 2 = 1 := by exact_mod_cast hX
  exact_mod_cast (by nlinarith : r = 1)

end Pivotal

variable [BraidedCategory C] [RibbonStructure C] [Finite (SimpleClass C)]

end HasPositiveDimensions

end CatLib.FusionCategory
