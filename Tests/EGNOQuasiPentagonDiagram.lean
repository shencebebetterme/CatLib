/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:30:52 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Quasi.PentagonDiagram

/-! Checks for the pentagon prior to passage to the endomorphism algebra. -/

open CatLib.FiberEnd

#check firstComparison
#check middleComparison
#check lastComparison
#check appendComparison
#check quasiAssociatorIso_pentagon

#print axioms Pentagon.first_left
#print axioms Pentagon.last_left
#print axioms Pentagon.middle_left
#print axioms Pentagon.middle_right
#print axioms Pentagon.last_right
#print axioms quasiAssociatorIso_pentagon
