/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:38:39 +08:00
-/
module

public import Mathlib.Data.ZMod.Basic

/-! # The group of order two and its sign character -/

@[expose] public section
namespace CatLib.CyclicTwo

abbrev Two := Multiplicative (ZMod 2)
def flip : Two := Multiplicative.ofAdd 1

theorem cases (u : Two) : u = 1 ∨ u = flip := by
  have t : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact (t u.toAdd).imp (congrArg Multiplicative.ofAdd) (congrArg Multiplicative.ofAdd)

@[simp] theorem flip_sq : flip * flip = 1 := by decide
@[simp] theorem flip_ne : flip ≠ 1 := by decide

/-- The nontrivial character when the characteristic is different from two. -/
def sign (k : Type*) [Ring k] : Two →* k where
  toFun g := if g = 1 then 1 else -1
  map_one' := ite_eq_left rfl
  map_mul' a b := by
    rcases cases a with rfl | rfl <;> rcases cases b with rfl | rfl <;> simp

@[simp] theorem sign_flip (k : Type*) [Ring k] : sign k flip = -1 := by simp [sign]

end CatLib.CyclicTwo
