/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:56:34 +08:00
-/
import CatLib.HopfAlgebra.ComoduleTensor.CorestrictionMonoidal

open CatLib CatLib.FiniteRightComodule

#check corestrict
#check corestrictEquivalence
#check corestrictTensorIso
#check corestrictMonoidal
#check corestrictForgetIso_isMonoidal
#check corestrict_fiberEquivalent

#print axioms CatLib.monoidalOfFiberIso
#print axioms CatLib.isMonoidal_monoidalOfFiberIso
#print axioms corestrictEquivalence
#print axioms corestrictMonoidal
#print axioms corestrict_fiberEquivalent
