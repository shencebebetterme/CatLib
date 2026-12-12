module

public import CatLib.FusionCategory.Finiteness.Categorifications
public import CatLib.FusionCategory.Finiteness.MultifusionRealizations
public import CatLib.FusionCategory.Finiteness.MultifusionTargets
public import CatLib.FusionCategory.Rigidity.SecondVanishing
public import CatLib.FusionCategory.Rigidity.ThirdVanishing
public import CatLib.FusionCategory.Grading.NilpotentTower
public import CatLib.FusionCategory.Grading.PrimePowerSolvability
public import CatLib.FusionCategory.Center.MoritaCriterion
public import CatLib.FusionCategory.Grading.InvertibleComponents
public import CatLib.FusionCategory.Grading.MarkedClasses
public import CatLib.FusionCategory.Grading.ExtensionObstructions
public import CatLib.Models.TambaraYamagami.ClassificationTheorem
public import CatLib.Models.TambaraYamagami.EquivalenceCriterion
public import CatLib.FusionCategory.Dimension.IntrinsicCodegree
public import CatLib.FusionCategory.GoodReduction.Existence
public import CatLib.FusionCategory.GoodReduction.Valuation
public import CatLib.Models.TambaraYamagami.GoodReduction
public import CatLib.FusionCategory.Rigidity.ConventionalComplex
public import CatLib.TensorCategory.Center.RelativeRigidRight
public import CatLib.FusionCategory.Obstruction.HigherSchur

/-! # Papers 27–38. Fusion categories, extensions and obstructions

The source numbers, editions, dependencies and remaining cases are in
`Fusion.md`. Each entry follows the relevant declaration to its proof.
`Tests/InfluentialFusion.lean` applies the results and checks their axioms.
-/

open CatLib CatLib.DavydovYetter

/-! ## 27. Etingof, Nikshych and Ostrik. On fusion categories -/

-- Theorems 2.28, 2.30 and 2.31. The first maps give formal rigidity
-- in the fusion case. The finiteness statements permit nonsimple units.
#check FormalAssociator.rigidity
#check tensor_formal_rigidity
#check Categorification.finite_categorifications
#check Categorification.finite_multifusion_categorifications
#check finite_tensorFunctors_to_multifusion

/-! ## 28. Gelaki and Nikshych. Nilpotent fusion categories -/

-- Theorem 3.5 and Corollary 3.7. The neutral component is the full
-- adjoint category. Every faithful grading is a quotient of this one.
#check fusionUniversalGrading_faithful
#check fusionUniversalGrading_neutral
#check fusionUniversalGrading_lift
#check PositiveBasis.Grading.lift_surjective
-- Theorem 3.10 and Corollary 3.11 use the grading by rational square classes.
#check IsWeaklyIntegralFusion.exists_squareClassGrading
#check isIntegralFusion_of_odd_globalFPDim
#check ClosedSimpleClasses.property_eq_units_of_trivial_grading

/-! ## 29. Etingof, Nikshych and Ostrik. Weakly group-theoretical and solvable fusion categories -/

-- Theorem 3.1. A braided equivalence of centers recovers a Morita witness.
#check LinearBraidedEquivalence.moritaOfCenters
#check categoricallyMoritaEquivalent_iff_equivalentCenters
-- Theorem 1.6 for prime powers over ℂ and the weakly group-theoretical case.
#check solvable_of_primePower
#check ClosedSimpleClasses.cyclicallyNilpotent_of_nilpotent_of_dvd
#check IsWeaklyGroupTheoreticalFusion.solvable_of_two_prime_dimension

/-! ## 30. Etingof, Nikshych and Ostrik. Fusion categories and homotopy theory -/

-- Theorem 6.1. The balanced product sends a pair to its tensor product.
#check FusionGrading.componentProduct
#check FusionGrading.componentInversePair
-- Theorem 1.3 and §8. The H² choices precede the H⁴ obstruction.
-- When it vanishes the H³ torsor parametrizes associators.
#check InvertibleBimoduleClass.IsMultiplicative.obstruction₃_eq_zero_iff_classes
#check PicardMultiplication.AssociativeProducts.torsor
#check InvertibleBimoduleClass.IsMultiplicative.extension_iff
#check PicardMultiplication.AssociativeProducts.associatorTorsor
#check FusionGrading.markedBrauerPicardClassification

/-! ## 31. Tambara and Yamagami. Fusion rules of self-duality -/

-- The group of labels is abelian. The equivalence recovers the
-- tensor category, and the ambiguity is exactly an isometry of parameters.
#check TambaraYamagami.add_comm_of_fusion
#check TambaraYamagami.classification_of_split
#check TambaraYamagami.equivalent_iff

/-! ## 32. Ostrik. On formal codegrees of fusion categories -/

-- Theorem 1.2 for fusion categories over ℂ. The representation can have
-- any positive finite dimension. No spherical structure is supplied.
#check InducedUnit.representationCodegree_isDNumber
#check InducedUnit.representationCodegree_conditions
#check IntrinsicSphericalization.intrinsicDimension_isDNumber

/-! ## 33. Etingof and Gelaki. Reductions of tensor categories modulo primes -/

-- Proposition 2.7 for common recoupling models. Pull back the duality
-- to obtain the two vacuum equations before specializing the matrices.
#check exists_normalized_pairing
#check FusionMultiplicity.Rules.Recoupling.vacuum_of_rigid
#check Categorification.recouplingPresentationLineIso
#check Categorification.table_eq_of_rigidForm
#check Categorification.specialize_away_from
#check FusionCategory.recouplingPresentation
#check FusionCategory.finite_bad_recoupling_primes
#check HasRecouplingReduction.valuation_fiber
-- Theorem 3.5, necessary direction for these reductions.
#check IsGroupTheoreticalFusion.goodPrime_simple_dimension
#check TambaraYamagami.goodPrime_iff

/-! ## 34. Gainutdinov, Haferkamp and Schweigert. Cohomology with coefficients -/

-- Corollary 3.18. For n > 0 every closed cochain has a primitive.
#check RelativeCenter.rightRigidCategory
#check exists_primitive
#check Multilinear.ocneanu

/-! ## 35. Faitg, Gainutdinov and Schweigert. Relative homological algebra -/

-- Theorem 1 and Corollary 4.7 in the fusion-source case, via a relative
-- injective resolution split by forgetting the half-braiding.
#check forgetSplitting
#check injective_term
#check Multilinear.comparisonIso
#check Multilinear.cohomologyEquiv

/-! ## 36. Liu, Palcoux and Wu. Fusion bialgebras and Fourier analysis -/

-- Corollary 8.5. A full character family tests dual Schur positivity.
-- Proposition 3.3 applies here to actual unitary ribbon realizations.
#check BasedRingData.dualSchur_iff
#check Categorification.unitary_dualSchur
#check no_unitaryRibbon_categorification

/-! ## 37. Etingof, Nikshych and Ostrik. Necessary condition for unitary categorification -/

-- Theorem 4.1(ii) for braided pseudo-unitary realizations, all arities.
#check Categorification.normalized_character_moment_nonneg

/-! ## 38. Davydov. Twisting of monoidal structures -/

-- Proposition 4, degrees two and three. The quotient allows precisely
-- gauges reducing to the identity over the dual numbers.
#check TensorDeformation.classEquiv
#check AssociatorDeformation.classEquiv
