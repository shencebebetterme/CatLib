module

public import Mathlib.CategoryTheory.Monoidal.Free.Coherence
public import CatLib.CategoryTheory.Monoidal.BraidedStrictification
public import CatLib.CategoryTheory.Monoidal.UnitComparison
public import CatLib.CategoryTheory.Monoidal.UnitUniqueness
public import CatLib.CategoryTheory.Monoidal.SkeletalBraidedFunctor
public import CatLib.FusionCategory.Pointed.PreMetricClassification
public import CatLib.CategoryTheory.Monoidal.CategoricalGroupClassification
public import CatLib.CategoryTheory.Abelian.ModuleEilenbergWatts
public import CatLib.CategoryTheory.Abelian.FiniteWattsMonoidal
public import CatLib.FusionCategory.Symmetric.NaturalDimension
public import CatLib.TensorCategory.RegularImageConsequences
public import CatLib.TensorCategory.Distinguished.RadfordUnitComparison
public import CatLib.HopfAlgebra.Radford.BraidedHopf
public import CatLib.HopfAlgebra.Radford.Bosonization
public import CatLib.TensorCategory.Pivotal.Semisimplification
public import CatLib.FusionCategory.Dimension.UnitaryRibbon

/-! # Papers 39–50. Coherence, reconstruction and semisimplification

The source notes in `Foundations.md` give the hypotheses and scope.
Run `Tests/InfluentialFoundations.lean` for applications and axiom checks.
-/

open CategoryTheory CatLib

/-! ## 39. Mac Lane, Natural associativity and commutativity -/

-- Coherence for monoidal words and the equivalence obtained by evaluating words.
#check FreeMonoidalCategory.subsingleton_hom
#check Strictification.strictMonoidalEquivalence
#check Strictification.strictMonoidalEquivalence_isMonoidal

/-! ## 40. Kock, Elementary remarks on units in monoidal categories -/

#check existsUnique_unit_comparison
#check existsUnique_unitIso
#check existsUnique_tensorator_unit

/-! ## 41. Joyal–Street, Braided tensor categories -/

-- Unit compatibility and strictification, followed by the scalar skeletal case.
#check CategoryTheory.braiding_leftUnitor
#check Strictification.evaluation_braiding
#check Strictification.strictMonoidalEquivalence_braided
#check Strictification.strictMonoidalEquivalence_inverse_braided
#check AbelianThreeCocycle.braidedFunctor_iff
#check PointedBraidedFusion.classification
#check PointedBraidedFusion.classificationOnModels

/-! ## 42. Baez–Lauda, Higher-Dimensional Algebra V. 2-Groups -/

#check CategoricalGroup.classification
#check CategoricalGroup.classification_classOf
#check CategoricalGroup.equivalent_iff

/-! ## 43. Watts, Intrinsic characterizations of some additive functors -/

-- A balanced map out of F(R) extends uniquely to F(X).
#check TensorPresentation.universal
#check ModuleEilenbergWatts.existsUnique_desc
#check ModuleEilenbergWatts.ofRightExact
#check FiniteEilenbergWatts.finite_eilenbergWatts

/-! ## 44. Deligne, Catégories tannakiennes -/

#check IsPositiveSymmetric.isTannakian
#check isTannakian_iff_positive
#check isZero_exteriorPower_iff_lt
#check symmetricDimension_nat_iff_exists_isZero_exteriorPower
#check isTannakian_iff_simple_symmetricDimension_nat
#check isTannakian_iff_symmetricDimension_nat
#check isTannakian_iff_exists_isZero_exteriorPower

/-! ## 45. Etingof–Ostrik, Finite tensor categories -/

#check QuasiTensorStructure.preservesProjectives_of_dominant
#check QuasiTensorStructure.regularObjectImage
#check QuasiTensorStructure.dimensionRatio_nat
#check QuasiTensorStructure.map_integralRegularObject

/-! ## 46. Etingof–Nikshych–Ostrik, An analogue of Radford's S⁴-formula -/

#check Radford.isomorphism
#check Radford.isomorphismMonoidal
#check Radford.isomorphism_unit
#check Radford.exists_power_monoidal

/-! ## 47. Radford, The structure of Hopf algebras with a projection -/

#check RadfordBiproduct.braidedHopfAlgebra
#check RadfordBiproduct.normalForm_mul
#check RadfordBiproduct.normalForm_comul
#check RadfordBiproduct.bosonizationEquiv
#check RadfordBiproduct.bosonizationEquiv_pure
#check RadfordBiproduct.bosonization_antipode

/-! ## 48. Barrett–Westbury, Spherical categories -/

-- Transport the tensor, then descend the pivot and check the resulting trace.
#check TensorStable.quotientMonoidal
#check TensorStable.projectMonoidal
#check TensorStable.quotientRigid
#check TensorStable.projectPivot_trace
#check TensorStable.projectPivot_spherical
#check PivotalStructure.trace_tensorStable
#check PivotalStructure.sphericalQuotient
#check PivotalStructure.sphericalQuotient_nondegenerate

/-! ## 49. Etingof–Ostrik, On semisimplification of tensor categories -/

-- Compute the ideal on summands before identifying the quotient's simples.
#check CyclicTrace.mem_radical_iff_components
#check CyclicTrace.mem_radical_iff
#check negligible_iff_entries
#check PivotalStructure.radical_tensor
#check PivotalStructure.tensor_radical
#check CyclicTrace.generators
#check CyclicTrace.simpleEquiv
#check CyclicTrace.simpleRepIso
#check CyclicTrace.gradedEquivalence
#check PivotalStructure.semisimplification
#check PivotalStructure.semisimplification_semisimple
#check PivotalStructure.semisimplification_fusion_iff

/-! ## 50. Galindo, On braided and ribbon unitary fusion categories -/

#check RibbonStructure.parameterize
#check RibbonStructure.ribbonTorsor
#check pseudoUnitary_iff_existsUnique_positiveRibbon
#check IsUnitaryRibbon.unique
-- The twist is automatically unitary. Standard solutions compute the positive trace.
#check IsUnitaryIso.of_scalar_torsion
#check unitary_app_of_simple
#check RibbonStructure.twist_unitary
#check DualitySolution.closures_of_positive_dimension
#check FusionCenter.PositiveRibbon.hasStandardSolutions
#check isUnitaryRibbon_iff_positive
#check pseudoUnitary_iff_existsUnique_unitaryRibbon
#check existsUnique_unitaryRibbon_of_weaklyIntegral
