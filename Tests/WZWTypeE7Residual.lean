/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:45:46 +08:00
-/
import CatLib.Modular.WZW.TypeE7Residual
import CatLib.Modular.WZW.TypeE7Fork

open CatLib.WZW.TypeE7

example : Function.Injective Fork.row := by intro i j; revert i j; decide +kernel

example : Function.Injective Critical.row := by intro i j; revert i j; decide +kernel

#print axioms four_tests
#print axioms Critical.det_twelve
#print axioms Fork.determinant
#print axioms residual_zero
#print axioms fork_zero
