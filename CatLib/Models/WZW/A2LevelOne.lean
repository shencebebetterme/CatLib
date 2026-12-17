/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:37:46 +08:00
-/
module

public import CatLib.Models.WZW.ALevelOne

/-! # The pointed model for type A₂ at level one

The vacuum, the vector representation and its contragredient have
degrees `0, 1, 2` in `ℤ/3`. The associator cocycle is trivial, and
both fundamental weights have twist `exp(2πi/3)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.A2LevelOne
open CategoryTheory MonoidalCategory

abbrev Label := Weight (.A 2) 1
abbrev Category := ALevelOne.Category 2
abbrev modular : ModularTensorCategory ℂ Category := ALevelOne.modular 2
abbrev line : Label → Category := ALevelOne.line 2
abbrev labels : Label ≃ SimpleClass Category := ALevelOne.labels 2
abbrev degree : Label ≃ ZMod 3 := ALevelOne.degree 2

/-- The vector representation, with Dynkin coordinates `(1,0)`. -/
def ω₁ : Label := ALevelOne.fundamental 2 0

/-- The contragredient vector representation, with Dynkin coordinates `(0,1)`. -/
def ω₂ : Label := ALevelOne.fundamental 2 1

@[simp] theorem degree_ω₁ : degree ω₁ = 1 := by decide
@[simp] theorem degree_ω₂ : degree ω₂ = 2 := by decide

theorem associator_trivial : (ALevelOne.cocycle 2).val.1 = 1 :=
  ALevelOne.associator_trivial 2 (by decide)

/-- Tensoring two vector lines gives the contragredient line. -/
def vectorSquare : line ω₁ ⊗ line ω₁ ≅ line ω₂ :=
  ALevelOne.tensorLines 2 ω₁ ω₁ ≪≫ eqToIso (congrArg line
    (show degree.symm (degree ω₁ + degree ω₁) = ω₂ by decide))

/-- The two fundamental lines have product the vacuum line. -/
def vectorDual : line ω₁ ⊗ line ω₂ ≅ line (Weight.vacuum _ _) :=
  ALevelOne.tensorLines 2 ω₁ ω₂ ≪≫ eqToIso (congrArg line
    (show degree.symm (degree ω₁ + degree ω₂) = Weight.vacuum _ _ by decide))

/-- The twist on either nonzero label is a primitive cube root of unity. -/
theorem twist_fundamental (a : Label) (h : a = ω₁ ∨ a = ω₂) :
    (RibbonCategory.ribbon (C := Category)).θ.hom.app (line a) =
      Complex.exp (2 * Real.pi * Complex.I / 3) • 𝟙 (line a) := by
  refine (ALevelOne.twist_casimir 2 a).trans ?_
  apply congrArg (fun z : ℂ => Complex.exp z • 𝟙 (line a))
  change Real.pi * Complex.I * (degree a).val * ((2+1 : ℕ) - (degree a).val : ℂ) / (2+1 : ℕ) = _
  rcases h with rfl | rfl
  · rw [show (degree ω₁).val = 1 by decide]
    push_cast
    ring
  · rw [show (degree ω₂).val = 2 by decide]
    push_cast
    ring

/-- The Hopf-link matrix uses the negative-exponent Fourier kernel in degree order. -/
theorem sMatrix_eq (a b : Label) :
    (RibbonCategory.ribbon (C := Category)).sMatrix ℂ (labels a) (labels b) =
      ZMod.stdAddChar (-(degree a * degree b)) := ALevelOne.sMatrix_eq 2 a b

end CatLib.WZW.A2LevelOne
