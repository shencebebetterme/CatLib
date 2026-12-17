/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:43:18 +08:00
-/
import CatLib.Models.WZW.SmallLevels

/-! # Named WZW models and the basic-form twists -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib CatLib.WZW

noncomputable section
variable (t : DynkinType) (k : ℕ)

example : ModularTensorCategory ℂ (A1.Category k) := A1.modular k
example : ModularTensorCategory ℂ (LevelZero.Category t) := LevelZero.modular t
example : ModularTensorCategory ℂ E8LevelOne.Category := E8LevelOne.modular
example : ModularTensorCategory ℂ G2LevelOne.Category := G2LevelOne.modular

example (a : Weight (.A 1) k) :
    (RibbonCategory.ribbon (C := A1.Category k)).θ.hom.app (A1.line k a) =
      a.twist • 𝟙 (A1.line k a) := A1.twist_casimir k a

example (a : Weight t 0) :
    (RibbonCategory.ribbon (C := LevelZero.Category t)).θ.hom.app (LevelZero.line t a) =
      a.twist • 𝟙 (LevelZero.line t a) := LevelZero.twist_casimir t a

example (a : Weight .E₈ 1) : a = Weight.vacuum _ _ := E8LevelOne.eq_vacuum a

example (a : Weight .G₂ 1) :
    (RibbonCategory.ribbon (C := G2LevelOne.Category)).θ.hom.app (G2LevelOne.line a) =
      a.twist • 𝟙 (G2LevelOne.line a) := G2LevelOne.twist_casimir a

open G2LevelOne in
example : Module.finrank ℂ (line ω₂ ⟶ line ω₂ ⊗ line ω₂) = 1 :=
  multiplicity ω₂ ω₂ ω₂

#print axioms CatLib.WZW.Weight.casimir_eq_sum
#print axioms CatLib.WZW.A1.modular
#print axioms CatLib.WZW.A1.twist_casimir
#print axioms CatLib.WZW.A1.tensorLines
#print axioms CatLib.WZW.LevelZero.twist_casimir
#print axioms CatLib.WZW.E8LevelOne.twist_casimir
#print axioms CatLib.WZW.G2LevelOne.modular
#print axioms CatLib.WZW.G2LevelOne.fundamentalSquare
#print axioms CatLib.WZW.G2LevelOne.twist_casimir
