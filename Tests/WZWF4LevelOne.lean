/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:50:00 +08:00
-/
import CatLib.Models.WZW.F4LevelOne

/-! # The opposite chiralities of the two level-one Fibonacci models -/

open CategoryTheory MonoidalCategory CatLib CatLib.WZW
noncomputable section

example : ModularTensorCategory ℂ F4LevelOne.Category := inferInstance
example : ModularTensorCategory ℂ G2LevelOne.Category := inferInstance

example : F4LevelOne.line F4LevelOne.ω₄ ⊗ F4LevelOne.line F4LevelOne.ω₄ ≅
    F4LevelOne.line (Weight.vacuum _ _) ⊞ F4LevelOne.line F4LevelOne.ω₄ :=
  F4LevelOne.fundamentalSquare

example : (RibbonCategory.ribbon (C := F4LevelOne.Category)).θ.hom.app
    (F4LevelOne.line F4LevelOne.ω₄) =
    Complex.exp (6 * Real.pi * Complex.I / 5) • 𝟙 (F4LevelOne.line F4LevelOne.ω₄) :=
  F4LevelOne.twist_fundamental

example : (RibbonCategory.ribbon (C := G2LevelOne.Category)).θ.hom.app
    (G2LevelOne.line G2LevelOne.ω₂) =
    Complex.exp (4 * Real.pi * Complex.I / 5) • 𝟙 (G2LevelOne.line G2LevelOne.ω₂) :=
  G2LevelOne.twist_fundamental

example : (RibbonCategory.ribbon (C := F4LevelOne.Category)).sMatrix ℂ
    (F4LevelOne.labels F4LevelOne.ω₄) (F4LevelOne.labels F4LevelOne.ω₄) = -1 :=
  F4LevelOne.sMatrix_eq _ _

example : (RibbonCategory.ribbon (C := G2LevelOne.Category)).sMatrix ℂ
    (G2LevelOne.labels G2LevelOne.ω₂) (G2LevelOne.labels G2LevelOne.ω₂) = -1 :=
  G2LevelOne.sMatrix_eq _ _

#print axioms F4LevelOne.modular
#print axioms F4LevelOne.labels
#print axioms F4LevelOne.rank
#print axioms F4LevelOne.multiplicity
#print axioms F4LevelOne.twist_casimir
#print axioms F4LevelOne.trace_line
#print axioms F4LevelOne.sMatrix_eq
