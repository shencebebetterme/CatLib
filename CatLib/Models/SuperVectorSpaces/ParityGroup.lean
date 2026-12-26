/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:54:29 +08:00
-/
/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The involution laws are adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Data.ZMod.Basic

/-! # The parity group shared by super vector spaces and superspaces -/

@[expose] public section
universe u
namespace CatLib.SuperVectorSpaces

/-- The group `ℤ/2` in the universe of the scalar field. -/
abbrev ParityGroup := ULift.{u} (Multiplicative (ZMod 2))

/-- The generator acts as `+1` on even vectors and `−1` on odd vectors. -/
def generator : ParityGroup.{u} := ⟨Multiplicative.ofAdd 1⟩

theorem generator_sq : generator.{u} * generator = 1 := by
  apply ULift.ext
  change (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1
  decide

theorem eq_one_or_generator (g : ParityGroup.{u}) : g = 1 ∨ g = generator := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact (h g.down).imp (fun e => ULift.ext e) (fun e => ULift.ext e)

theorem generator_ne_one : generator.{u} ≠ 1 := fun e =>
  (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) (congrArg ULift.down e)

theorem ParityGroup.mul_self (z : ParityGroup.{u}) : z * z = 1 := by
  rcases eq_one_or_generator z with rfl | rfl
  · exact one_mul _
  · exact generator_sq

theorem ParityGroup.mul_mul_self (z z' : ParityGroup.{u}) : z * (z * z') = z' := by
  rw [← mul_assoc, ParityGroup.mul_self, one_mul]

end CatLib.SuperVectorSpaces
