module

public import CatLib.FusionCategory.Pointed.GradedPresentation
public import CatLib.Models.GradedVec.Twist.LabeledClassification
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
#check CatLib.TwistedGradedVec.ofClass
#check CatLib.TwistedGradedVec.equivalent_ofClass
#check CatLib.TwistedGradedVec.gaugeTensor
#check CatLib.TwistedGradedVec.equivalent_of_cohomologyClass_eq

-- With degrees fixed, Vec_G^ω and Vec_G^η are linearly tensor equivalent exactly when [ω] = [η].
#check CatLib.TwistedGradedVec.equivalent_preserving_lines_iff

-- The tensor-invertible classes of Vec_G^ω form the group G, via g ↦ [k_g].
-- A tensor equivalence of two models therefore recovers an isomorphism of grading groups.
#check CatLib.TwistedGradedVec.gradingGroupEquiv
#check CatLib.TwistedGradedVec.gradingGroupOfEquivalence

-- In a pointed fusion category the multiplicity spaces Hom(S_g,X) give a graded
-- presentation with a natural comparison F(X) ⊗ F(Y) ≅ F(X ⊗ Y).
#check CatLib.PointedFusionCategory.exists_gradedPresentation
