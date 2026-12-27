/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 11:11:16 +08:00
-/
module

public import CatLib.TensorCategory.TensorPower
public import CatLib.CategoryTheory.Monoidal.Grothendieck

/-! # Tensor powers in the Grothendieck ring -/

public section
namespace CatLib.GrothendieckRing
open CategoryTheory Limits

/-- The object class of a tensor power is the corresponding ring power. -/
@[simp] theorem of_tensorPowerObject {C : Type*} [Category* C] [HasZeroMorphisms C]
    [MonoidalCategory C] (X : C) (n : ℕ) : of (tensorPowerObject X n) = of X ^ n := by
  induction n with
  | zero => rw [tensorPowerObject, of_unit, pow_zero]
  | succ n ih => rw [tensorPowerObject, of_tensor, ih, pow_succ']

end CatLib.GrothendieckRing
