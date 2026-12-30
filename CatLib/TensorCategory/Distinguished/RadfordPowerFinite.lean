/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:34:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FiniteInvertibleClasses
public import CatLib.TensorCategory.Classification
public import Mathlib.GroupTheory.OrderOfElement

/-! # Finite order of an invertible object (EGNO 7.19.2)

When the unit is simple each invertible object is simple. Thus finiteness
of the simple classes suffices to make the group of invertible classes
finite, even without assuming the category semisimple.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The tensor power represents the ordinary power in the skeleton monoid. -/
theorem toSkeleton_tensorPowerObject (X : C) (n : ℕ) :
    toSkeleton (tensorPowerObject X n) = toSkeleton X ^ n := by
  induction n with
  | zero => rw [tensorPowerObject, pow_zero, Skeleton.one_eq]
  | succ n ih => rw [tensorPowerObject, Skeleton.toSkeleton_tensorObj, ih, pow_succ']

variable [HasZeroMorphisms C] [Simple (𝟙_ C)] [Finite (SimpleClass C)]

/-- An invertible object has a positive tensor power isomorphic to the unit. -/
theorem IsTensorInvertible.exists_tensorPower_iso_unit {D : C} (h : IsTensorInvertible D) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (tensorPowerObject D n ≅ 𝟙_ C) := by
  let := finite_tensorUnits (C := C)
  obtain ⟨u, hu⟩ := (isTensorInvertible_iff_isUnit D).mp h
  refine ⟨orderOf u, orderOf_pos u, toSkeleton_eq_toSkeleton_iff.mp ?_⟩
  rw [toSkeleton_tensorPowerObject, ← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]
  rfl

end CatLib
