/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:40:44 +08:00
-/
module

public import CatLib.FusionCategory.AlgebraBlocks
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Local normalization of a Fibonacci generator

The inclusion of the unit and the trivalent vertex determine splittings
of the two summands of `A ⊗ A`. The recoupling equations specify the
basis in which the elementary interchange of He–Liu, §§4–5, has the form
used in He–Liu–Palcoux, §9.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The coefficient `α = φ - 1` in the descent-scaled basis. -/
def alpha : ℂ := (φ : ℂ) - 1

/-- The two splittings and the change of basis between the two path
orders in `A ⊗ A ⊗ A`. On the `A` channel the matrix is
`!![α, 1; α, -α]`, where the unit intermediate channel comes first. -/
structure Local (A : C) where
  cup : 𝟙_ C ⟶ A ⊗ A
  cap : A ⊗ A ⟶ 𝟙_ C
  tr : A ⟶ A ⊗ A
  mul : A ⊗ A ⟶ A
  cup_cap : cup ≫ cap = 𝟙 _
  tr_mul : tr ≫ mul = 𝟙 _
  cup_mul : cup ≫ mul = 0
  tr_cap : tr ≫ cap = 0
  total : cap ≫ cup + mul ≫ tr = 𝟙 _
  unit : cup ≫ A ◁ tr ≫ (α_ A A A).inv = cup ≫ tr ▷ A
  move : (ρ_ A).inv ≫ A ◁ cup ≫ (α_ A A A).inv =
    alpha • ((λ_ A).inv ≫ cup ▷ A) + alpha • (tr ≫ tr ▷ A)
  stay : tr ≫ A ◁ tr ≫ (α_ A A A).inv =
    ((λ_ A).inv ≫ cup ▷ A) + (-alpha) • (tr ≫ tr ▷ A)

end CatLib.Fibonacci
