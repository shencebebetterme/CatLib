module

public import CatLib.Models.GradedVec.Twist.Cohomology
public import CatLib.Models.GradedVec.Twist.GradingGroup
public import CatLib.Models.GradedVec.TwistedFusion

/-! # Pointed and group-theoretical fusion categories -/

-- Vec_G^ω has finite-dimensional graded spaces as objects and associator ω(a,b,c).
-- It is a pointed fusion category when G is finite.
#check CatLib.TwistedGradedVec
#check CatLib.TwistedGradedVec.pointedFusionStructure

-- The class [ω] belongs to H³(G,kˣ). Equality [ω] = [η] yields a k-linear
-- tensor equivalence whose tensorator on grades a,b is multiplication by j(a,b).
#check CatLib.IsAssociatorCocycle.cohomologyClass_eq_iff
#check CatLib.TwistedGradedVec.gaugeTensor
#check CatLib.TwistedGradedVec.equivalent_of_cohomologyClass_eq

-- The tensor-invertible classes of Vec_G^ω form the group G, via g ↦ [k_g].
-- A tensor equivalence of two models therefore recovers an isomorphism of grading groups.
#check CatLib.TwistedGradedVec.gradingGroupEquiv
#check CatLib.TwistedGradedVec.gradingGroupOfEquivalence
