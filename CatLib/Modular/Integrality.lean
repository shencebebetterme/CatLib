/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.GlobalDimPositive
public import CatLib.Modular.Characters
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section
open CatLib
/-! # Integrality and non-vanishing of the dimension -/

open CategoryTheory MonoidalCategory Matrix

namespace CatLib.FusionCategory

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonStructure C] [IsFusionCategory k C] [Finite (SimpleClass C)]

/-- In characteristic zero the dimension of a pre-modular category is nonzero. -/
theorem sphericalDim_ne_zero [CharZero k] : sphericalDim k C ≠ 0 := by
  rw [sphericalDim_eq_globalDim]
  exact globalDim_ne_zero_of_charZero k

end CatLib.FusionCategory
