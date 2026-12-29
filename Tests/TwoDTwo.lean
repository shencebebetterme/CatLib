/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:52:20 +08:00
-/
import CatLib.Models.TwoDTwo.Unitary

/-! Regression checks for the actual 2D2 tensor model, including the
multiplicity-two summands, the order-two sign and a translated pentagon. -/

open CatLib CategoryTheory
noncomputable section
namespace TwoDTwoTest
open TwoDTwo

example : FusionTable.Realization.{1, 0} ℂ RankFour.Model.evenPart2D2.table_laws :=
  realization

example : GradedHilbert.UnitaryModel realization.C := unitaryModel

example : Nat.card (SimpleClass realization.C) = 4 := by
  rw [← Nat.card_congr realization.identification.indices]
  exact Nat.card_fin _

example : categoryTable ℂ labels 2 2 = ![1, 0, 2, 2] := by
  rw [table]
  funext i
  revert i
  decide +kernel

example : categoryTable ℂ labels 2 3 = ![0, 1, 2, 2] := by
  rw [table]
  funext i
  revert i
  decide +kernel

example : recoupling.F 1 1 1 1 rules.vacuum rules.vacuum = -1 := by
  exact (vacuum 1).trans (by norm_num)

example : recoupling.F 3 3 3 3 rules.vacuum rules.vacuum = (Real.sqrt 5 : ℂ) - 2 := by
  have h : (Coeff.t : ℂ) ^ 3 = (Real.sqrt 5 : ℂ) - 2 := by exact_mod_cast Coeff.t_cube
  exact (vacuum 3).trans (by norm_num [h])

example : symbols.PentagonAt 3 2 3 3 := pentagon 3 2 3 3

end TwoDTwoTest

#print axioms CatLib.TwoDTwo.pentagon
#print axioms CatLib.TwoDTwo.realization
#print axioms CatLib.TwoDTwo.unitaryModel
#print axioms CatLib.TwoDTwo.unitary_represents
