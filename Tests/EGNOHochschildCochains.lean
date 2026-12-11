import CatLib.TensorCategory.Module.HochschildDegree
import CatLib.TensorCategory.Module.HochschildMultiplication

open CatLib.InternalHochschild

#check Words.equivalence
#check Words.compatible_iff_steps
#check wordComponents_apply
#check degreeEquiv
#check tensorFunctorEquiv
#check coefficient_eval
#check coefficient_mul_eval

#print axioms Words.equivalence
#print axioms degreeEquiv
#print axioms tensorFunctorEquiv
#print axioms coefficient_eval
#print axioms coefficient_mul_eval
