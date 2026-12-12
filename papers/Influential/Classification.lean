module

public import CatLib.Classification.RankTwo.Center.CenterBraiding
public import CatLib.Classification.RankTwo.ModularMatrix
public import CatLib.Classification.RankThree.MainTheorem
public import CatLib.Classification.RankThree.Consequences
public import CatLib.Classification.RankFour.DualPairTables
public import CatLib.FusionCategory.Grothendieck.NearGroup
public import CatLib.FusionCategory.Grading.TwoPrimeNonintegral
public import CatLib.FusionCategory.Finiteness.ConjugateDimension
public import CatLib.FusionCategory.Indicators.GlobalCodegreeMoments

/-! # Papers 51–57. Classification of fusion categories

See `Classification.md` for editions, hypotheses and remaining cases.
The client `Tests/InfluentialClassification.lean` checks applications
and audits every declaration below.
-/

open CatLib CatLib.FusionCenter

/-! ## 51. Ostrik. Fusion categories of rank 2 -/

-- Corollary 2.1 and Theorem 2.1. The two surviving based rings
-- are realized by parity-graded spaces and the Fibonacci category.
#check RankTwo.Presentation.exists_braiding_of_positive
#check RankTwo.Presentation.coefficient_le_one
#check RankTwo.classification
#check RankTwo.parity_realization
#check RankTwo.fibonacci_realization

/-! ## 52. Ostrik. Pivotal fusion categories of rank 3 -/

-- Theorem 1.1 at the level of based rings. Sphericality is deduced
-- for the given category and every row has a unitary realization.
#check RankThree.theorem_1_1
#check RankThree.categorification_iff_globalFPDim_eq
#check RankThree.fusionMultiplicity_le_two

/-! ## 53. Larson. Pseudo-unitary non-self-dual fusion categories of rank 4 -/

-- Theorem 1.1. Fixing the ordering (unit, self-dual, dual pair)
-- gives the two lists even without a pseudo-unitarity assumption.
#check RankFour.nonselfdual_spherical
#check RankFour.DualPairCover.two_families
#check RankFour.nearGroup_parameter
#check RankFour.SFamily.parameter_le_one
#check RankFour.dualPair_tables

/-! ## 54. Siehler. Near-group categories -/

-- The square of the extra simple for an arbitrary group of labels.
-- Theorem 1.1 on the order of the group is verified here for C₃.
#check category_nearGroup_square
#check RankFour.nearGroupC3_order_control

/-! ## 55. Etingof, Gelaki and Ostrik. Classification of fusion categories of dimension pq -/

-- Theorem 3.1, grading and dimension conclusions. A nonintegral
-- simple forces a faithful binary grading with a pointed neutral part.
#check IsWeaklyIntegralFusion.exists_binary_grading
#check FusionGrading.nonintegral_two_prime

/-! ## 56. Ostrik. Remarks on global dimensions of fusion categories -/

-- Theorem 3.1.1 for distinct one-dimensional characters.
-- Theorem 5.1.1 for a family admitting
-- pseudo-unitary conjugates, with the intrinsic global dimension fixed.
#check reciprocal_square_first_moment
#check pseudoUnitary_conjugate_iff_dimension
#check boundedFusionTables_finite
#check bounded_tables_of_conjugate_dimension
#check finite_tensor_family_of_conjugate_dimension

/-! ## 57. Rowell, Stong and Wang. On classification of modular tensor categories -/

-- Theorem 3.1 for realized matrices in the positive Hopf-link convention.
#check RankTwo.Presentation.diagonal_of_modular
#check RankTwo.modular_matrix
