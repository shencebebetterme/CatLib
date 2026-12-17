/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:17:21 +08:00
-/
module

import CatLib.TensorCategory.Module.HochschildRightFace
import CatLib.TensorCategory.Module.HochschildInnerFaces
import CatLib.TensorCategory.Module.HochschildTensorIdentity
import CatLib.TensorCategory.Module.HochschildUnit

open CatLib.InternalHochschild

#check differential_zero
#check coefficient_mul
#check transposeForm_nestForm
#check coefficientWord_mergeFace
#check wordComponents_leftFace
#check lastComponent_rightFace
#check tensorFunctorEquiv_multiplyWord

#print axioms differential_zero
#print axioms coefficient_mul
#print axioms coefficientWord_mergeFace
#print axioms wordComponents_leftFace
#print axioms lastComponent_rightFace
#print axioms tensorFunctorEquiv_multiplyWord
