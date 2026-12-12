module

public import CatLib.TwoCategory.HigherAlgebra

/-! # Algebras and higher Morita theory

The [guide](HigherAlgebra.md) records the hypotheses and open parts.
The [clients](../../Tests/InfluentialHigherAlgebra.lean) apply the results.
-/

open CategoryTheory CatLib CatLib.TwoCategory

/-! ## 91. Décoppet · finite semisimple module 2-categories -/
#check Gray.External.regular
#check Gray.External.Bimodule.multiply
#check Gray.External.LeftAction.orbit
#check Gray.External.Linear.obj_eq_orbit
#check Gray.External.Transformation.id
#check Gray.External.Modification.comp
#check Gray.Ordered.Reflection.represents
#check Gray.Ordered.Reflection.internalEnd
#check Gray.Ordered.Reflection.reconstruction
#check Gray.Ordered.Reflection.ofAlgebra

/-! ## 92. Décoppet · rigid and separable algebras -/
#check Gray.Algebra.regular
#check Gray.Algebra.id
#check Gray.Algebra.Hom.regular
#check Gray.Ordered.freeAdjunction
#check TwoVect.algebraClassEquiv
#check TwoVect.AlgebraObject.Map.homEquivalence
#check TwoVect.rigidAlgebraClassEquiv
#check TwoVect.connectedRigidAlgebraClassEquiv
#check TwoVect.AlgebraObject.doubleOpposite
#check TwoVect.AlgebraObject.braidingEquiv
#check BimoduleFunctor.adjoint
#check BimoduleFunctor.adjoint_left_triangle
#check BimoduleFunctor.adjoint_right_triangle
#check TwoVect.AlgebraObject.separable_of_bimodule_product
#check ModCat.separableOfDominant
#check TwoVect.Enveloping.ofMultifusionIso
#check TwoVect.AlgebraObject.envelopingIso
#check TwoVect.AlgebraObject.separableMultiplication

/-! ## 93. Décoppet · the Morita theory of fusion 2-categories -/
#check TwoVect.Algebra.moduleBiequivalence
#check TwoVect.InternalModule.lineator_unique
#check TwoVect.Algebra.regularBimodule
#check TwoVect.RelativeProduct.homEquivalence
#check TwoVect.RelativeProduct.existsUnique_cell
#check TwoVect.InternalBimodule.productRegular
#check Morita.modificationEquiv
#check Morita.evaluationFullyFaithful
#check Morita.Actions.bimodule
#check Morita.tensorEquivalence
#check Morita.generates
#check Morita.bimoduleEvaluationFullyFaithful
#check Morita.bimoduleModificationEquiv
#check Gray.Ordered.relativeIsColimit
#check Gray.Ordered.evaluate_comp
#check Gray.Ordered.wattsBiequivalence
#check Gray.Ordered.wattsEquivariant
#check Gray.Ordered.wattsPseudonat
#check Gray.Ordered.RightAction.modificationUnique
#check Gray.Ordered.morita
#check Gray.Ordered.morita_iff
#check Gray.Ordered.RightAction.doubleCentralizer
