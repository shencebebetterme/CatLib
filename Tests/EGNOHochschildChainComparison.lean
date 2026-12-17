/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:40:06 +08:00
-/
module

import CatLib.TensorCategory.Module.HochschildChainComparison

open CatLib.InternalHochschild

#check Words.tensorBoundary
#check wordComponents_rightFace
#check wordComponents_mergeFace
#check wordComponents_differential
#check tensorFunctorEquiv_differential
#check tensorComparisonIso
#check tensorCohomologyEquiv

#print axioms wordComponents_rightFace
#print axioms wordComponents_mergeFace
#print axioms wordComponents_differential
#print axioms tensorFunctorEquiv_differential
#print axioms tensorComparisonIso
#print axioms tensorCohomologyEquiv
