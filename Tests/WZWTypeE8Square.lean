/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:59:53 +08:00
-/
import CatLib.Modular.WZW.TypeE8Square
import CatLib.Modular.WZW.TypeE8Diagonal

open CatLib.WZW.TypeE8

example := adjoint_retract (k := 3) le_rfl

#print axioms Matching.kill_one
#print axioms adjoint_occurs
#print axioms adjoint_retract
#print axioms diagonal_bound
