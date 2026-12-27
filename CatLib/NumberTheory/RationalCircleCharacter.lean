/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:21:14 +08:00
-/
module

public import CatLib.NumberTheory.QuadraticCharacterSum
public import Mathlib.Topology.Instances.AddCircle.Defs

/-! # The exponential character on rational classes modulo one -/

@[expose] public section
noncomputable section
namespace CatLib
open Complex

theorem rationalCircle_periodic : Function.Periodic (fun x : ℚ => expPiI (2 * x)) 1 := by
  intro x
  dsimp only
  rw [mul_add, AddChar.map_add_eq_mul, show (1 : ℚ) = ((1 : ℤ) : ℚ) from Int.cast_one.symm,
    expPiI_two_mul, mul_one]

/-- The canonical additive character of `ℚ/ℤ`. -/
def rationalCircleChar : AddChar (AddCircle (1 : ℚ)) ℂ where
  toFun := rationalCircle_periodic.lift
  map_zero_eq_one' := by
    change expPiI (2 * 0) = 1
    rw [mul_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' x y := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    change expPiI (2 * (x + y)) = expPiI (2 * x) * expPiI (2 * y)
    rw [mul_add, AddChar.map_add_eq_mul]

theorem rationalCircleChar_coe (x : ℚ) :
    rationalCircleChar (x : AddCircle (1 : ℚ)) = expPiI (2 * x) := rfl

theorem rationalCircleChar_eq_exp (x : ℚ) :
    rationalCircleChar (x : AddCircle (1 : ℚ)) = cexp (2 * Real.pi * I * x) := by
  rw [rationalCircleChar_coe, expPiI_apply]
  congr 1
  push_cast
  ring

end CatLib
