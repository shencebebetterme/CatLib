/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:08:10 +08:00
-/
import CatLib.Models.WZW.A1Verlinde
import CatLib.Models.WZW.A1Supported

/-! # The character and divided-power computations agree in type A₁ -/

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section
variable (k : ℕ) (a b c : Weight (.A 1) k)

example : (DynkinType.A 1).verlinde k a b c =
    (SlTwo.fusionCoeff k (a.val 0) (b.val 0) (c.val 0) : ℂ) :=
  A1Step.verlinde k a b c

example : (DynkinType.A 1).verlinde k a b c =
    (Module.finrank ℂ (A1Step.line k c ⟶ A1Step.line k a ⊗ A1Step.line k b) : ℂ) := by
  rw [A1Step.verlinde, A1Step.multiplicity]

#print axioms A1Step.verlinde_fundamental
#print axioms A1Step.verlinde
