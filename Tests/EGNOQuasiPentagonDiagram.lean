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
