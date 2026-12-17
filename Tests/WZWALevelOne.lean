/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:39:44 +08:00
-/
import CatLib.Models.WZW.A2LevelOne

/-! # The level-one type A family, including both parities of the rank -/

open CategoryTheory MonoidalCategory CatLib CatLib.WZW
noncomputable section

example (n : ℕ) [NeZero n] : ModularTensorCategory ℂ (ALevelOne.Category n) := inferInstance

example (n : ℕ) [NeZero n] :
    Nat.card (SimpleClass (ALevelOne.Category n)) = n + 1 := ALevelOne.rank n

example : ALevelOne.line 1 (Weight.vacuum _ _) ≅ 𝟙_ (ALevelOne.Category 1) :=
  ALevelOne.vacuumIso 1

example (n : ℕ) [NeZero n] (a : ALevelOne.Label n) :
    (RibbonCategory.ribbon (C := ALevelOne.Category n)).θ.hom.app (ALevelOne.line n a) =
      a.twist • 𝟙 (ALevelOne.line n a) :=
  ALevelOne.twist_eq_weight n a

-- The semion's nontrivial associator is essential for the odd-rank case.
example :
    let x := Multiplicative.ofAdd (1 : ZMod 2)
    ((ALevelOne.cocycle 1).val.1 x x x : ℂ) = -1 := by
  intro x
  change ((ALevelOne.phase 1 ^ (ALevelOne.lift 1 x *
    (ALevelOne.lift 1 x + ALevelOne.lift 1 x - ALevelOne.lift 1 (x*x))) : ℂˣ) : ℂ) = _
  rw [show ALevelOne.lift 1 x = 1 by decide, show ALevelOne.lift 1 (x*x) = 0 by decide,
    Units.val_zpow_eq_zpow_val, ALevelOne.phase, Units.val_mk0, ← Complex.exp_int_mul]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

example : ModularTensorCategory ℂ A2LevelOne.Category := inferInstance

example : A2LevelOne.line A2LevelOne.ω₁ ⊗ A2LevelOne.line A2LevelOne.ω₂ ≅
    𝟙_ A2LevelOne.Category := A2LevelOne.vectorDual ≪≫ ALevelOne.vacuumIso 2

example : Module.finrank ℂ (A2LevelOne.line A2LevelOne.ω₂ ⟶
    A2LevelOne.line A2LevelOne.ω₁ ⊗ A2LevelOne.line A2LevelOne.ω₁) = 1 :=
  (ALevelOne.multiplicity 2 _ _ _).trans (ite_eq_left (by decide))

#print axioms AbelianThreeCocycle.RibbonModel.modular
#print axioms ALevelOne.modular
#print axioms ALevelOne.degree
#print axioms ALevelOne.trace_line
#print axioms ALevelOne.twist_casimir
#print axioms ALevelOne.twist_eq_weight
#print axioms ALevelOne.sMatrix_eq
#print axioms ALevelOne.multiplicity
#print axioms A2LevelOne.vectorSquare
#print axioms A2LevelOne.twist_fundamental
