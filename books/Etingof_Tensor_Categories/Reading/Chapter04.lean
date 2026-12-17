/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 19:14:56 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.UnitOrbit
import CatLib.Classification.RankTwo.MainTheorem
import CatLib.FusionCategory.FusionMultiplicity.Associator
import CatLib.Models.SlTwo.EvenFusion
import CatLib.Models.SlTwo.Racah
import CatLib.TensorCategory.CrossedProduct
import CatLib.HopfAlgebra.QuasiRep.Maschke
import CatLib.TensorCategory.Equivariantization.StabilizerIrreducible
public import CatLib.TensorCategory.DeligneFusion
public import CatLib.RepresentationTheory.Reductive
public import CatLib.RepresentationTheory.ChevalleyGroup

public import CatLib.TensorCategory.OneSidedRigidity
public import CatLib.TensorCategory.UnitExtensionVec
public import CatLib.TensorCategory.DeligneTensorLift
public import CatLib.TensorCategory.GroupRingClassification
public import CatLib.RepresentationTheory.Chevalley
public import CatLib.RepresentationTheory.UnipotentInvariants
public import CatLib.TensorCategory.LoewyCriterion
public import CatLib.TensorCategory.Semisimple.GradingCharacter
public import CatLib.TensorCategory.Semisimple.GradingClassification
public import CatLib.TensorCategory.Semisimple.CentralSeries
public import CatLib.TensorCategory.Equivariantization.MultiplicityDimension
public import CatLib.TensorCategory.ExactQuantumTrace
public import CatLib.TensorCategory.GrothendieckDimension
public import CatLib.TensorCategory.Pivotal.Character
public import CatLib.TensorCategory.Pivotal.FiniteLengthTrace
public import CatLib.TensorCategory.PointedChevalley
public import CatLib.TensorCategory.QuantumTraceLaws
public import CatLib.TensorCategory.Semisimple.GrothendieckRing
public import CatLib.TensorCategory.Semisimple.TensorUnitEnd
public import CatLib.FusionCategory.Center.CharacterProjector
public import CatLib.FusionCategory.DeligneProduct
public import CatLib.FusionCategory.Grading.CentralSeries
public import CatLib.FusionCategory.Pointed.Classification
public import CatLib.FusionCategory.Sphericalization.Saturation
public import CatLib.TensorCategory.Equivariantization.Dimension

import CatLib.Models.TambaraYamagami.Dimension
import CatLib.Models.TambaraYamagami.Pentagon

public import CatLib.FusionCategory.Pointed.Basic

public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit
public import CatLib.TensorCategory.Pivotal.SemisimpleTraces
public import CatLib.FusionCategory.FusionTensorPowers
public import CatLib.CategoryTheory.Monoidal.Duality.DualExactness
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import CatLib.TensorCategory.Equivariantization
public import CatLib.Models.FiniteGroupRepresentations
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.FusionCategory.FusionGradings
public import CatLib.Models.GradedVec.Twist
public import CatLib.FusionCategory.Grothendieck.GrothendieckEquiv
public import CatLib.FusionCategory.Grothendieck.MultifusionRing
public import CatLib.TensorCategory.Pivotal.Hierarchy
public import CatLib.TensorCategory.Exactness.TensorImages
public import CatLib.Models.FiniteVectorSpaces.Dimension
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RepresentationTheory.Rep.Basic

namespace books.Etingof_Tensor_Categories

open CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ## Chapter 4. Tensor categories -/
section Chapter04

/-! ### §4.1. Tensor and multitensor categories -/

-- Chapters 1–4 usually take k algebraically closed. Section 4.16 discusses descent. All category
-- classes below specify the Mathlib structures. The `Is...` predicates test the axioms when
-- those structures have already been chosen.

-- Definition 4.1.1 · p. 65. A multitensor category is locally finite, rigid, abelian and linear
-- over k, with tensor product bilinear on morphisms. A tensor category has scalar endomorphisms of
-- its unit. Multifusion adds semisimplicity and finitely many simple classes. Fusion imposes both
-- sets of conditions. The semisimple constructors derive the required projective covers. Use `letI
-- := SimpleClass.fintype k C` to index a matrix or sum.
#check MultitensorCategory
#check TensorCategory
#check MultifusionCategory
#check FusionCategory
#check IsFusionCategory
#check FusionCategory.ofExisting
#check MultifusionCategory.ofSemisimple
#check FusionCategory.ofSemisimple
#check SimpleClass.fintype

-- Example 4.1.2 · p. 65. Vec is fusion over any field. For a group G, Vec_G is a tensor category.
-- Its simple lines are indexed by G, so it is fusion exactly when G is finite. For finite G
-- every cocycle twist Vec_G^ω is fusion as well. For Rep(G), the fusion assertion assumes finite G
-- and characteristic zero or coprime to the group order.
#check FiniteVectorSpaces.fusion
#check GradedVec.tensorCategory
#check GradedVec.fusion
#check GradedVec.fusion_iff_finite
#check TwistedGradedVec.fusion
#check FiniteGroupRepresentations.fusion
#check RingCategory.simpleUnit
#check FusionCategory.simpleUnit

-- Example 4.1.3 · p. 65. Bimodules of a finite-dimensional semisimple algebra give a multifusion
-- category. Its tensor unit is A, and it is fusion precisely for a single matrix block over the
-- algebraically closed field. For n blocks, composition is multiplication of n × n matrices of
-- vector spaces.

/-! ### §4.2. Exactness of the tensor product -/

-- Proposition 4.2.1 · p. 66. Tensoring with any fixed object on either side preserves short exact
-- sequences.
#check tensorLeft_shortExact
#check tensorRight_shortExact

-- Remark 4.2.2 · p. 66. Rigidity forces biadditivity in the abelian setting. Scalar linearity is an
-- extra condition, as the example of complex bimodules with conjugated right action shows.
#check MonoidalLinear

-- Definition 4.2.3 · p. 66. A multiring category requires a bilinear, biexact tensor product. A
-- ring category also has scalar endomorphisms of its tensor unit.
#check MultiringCategory
#check RingCategory

-- Example 4.2.4 · p. 66. For any monoid G, Vec_G is a ring category under convolution (2.17).
-- Every short exact sequence splits degree by degree, so tensoring on either side preserves it.
-- The unit is the line in degree one and its endomorphisms are the scalars.
#check GradedVec.ringCategory
#check GradedVec.unit_scalars

-- Definition 4.2.5 · p. 66. A quasi-tensor functor has natural invertible tensor comparisons and
-- preserves the unit, along with k-linearity, exactness and faithfulness. A tensor functor has
-- coherent monoidal comparisons.
#check QuasiTensorStructure
#check IsTensorFunctor

-- Remark 4.2.6 · p. 66. Exactness and faithfulness belong to EGNO's terminology for tensor
-- functors.

-- Example 4.2.7 · p. 66. Distinct associator cohomology classes obstruct monoidality of the
-- identity between twisted graded categories, even though its tensor comparison can be chosen
-- without coherence.

-- Proposition 4.2.8 · p. 67. In a multiring category the image of f ⊗ g is naturally identified,
-- as a subobject, with the tensor product of the two images. Biexactness preserves the epimorphism
-- and monomorphism of the image factorization.
#check imageTensorIso
#check imageTensorIso_hom_comp_ι

-- Proposition 4.2.9 · p. 67. Dualizing reverses each short exact sequence to a short
-- exact sequence. Each version requires only its own one-sided duals.
#check rightDual_shortExact
#check leftDual_shortExact

-- Proposition 4.2.10 · pp. 67–68. A finite ring category with all EGNO left duals is a tensor
-- category. The double dual is exact and fully faithful. By 4.2.11 it permutes the simples,
-- hence their projective covers. Presentations by those covers give essential surjectivity.
-- EGNO's given left duals are Mathlib's right duals.
#check doubleDualFullyFaithful
#check doubleDual_shortExact
#check GrothendieckRing.doubleDualRepIso
#check SimpleProjectiveCovers.map_obj_iso
#check SimpleProjectiveCovers.essSurj_of_mem_essImage
#check RingCategory.doubleDual_isEquivalence
#check RingCategory.leftRigidCategory
#check RingCategory.isTensorCategory
#check RingCategory.finiteTensorCategory

-- Lemma 4.2.11 · p. 68. Duality permutes the finite set of simple classes of each fixed FP
-- dimension. This step enters the proof of 4.2.10. EGNO left duality preserves FP dimension and
-- permutes the simple classes in each FP dimension stratum. No right duals or semisimplicity are
-- needed.
#check GrothendieckRing.fpDim_dual
#check GrothendieckRing.simple_dual_rep
#check GrothendieckRing.simpleDualPermutation
#check GrothendieckRing.simpleDualPermutation_apply

-- Proposition 4.2.12 · p. 68. For an exact pairing X,Y and projective P, the objects P ⊗ X
-- and Y ⊗ P are projective. This uses exactness of tensoring with the given dual.
#check projective_tensor_of_pairing

-- Corollary 4.2.13 · p. 68. With left duals in EGNO's convention, projectivity of the unit
-- is equivalent to every object being a finite direct sum of simples.
#check projective_unit_iff_semisimple

-- Remark 4.2.14 · p. 68. For Rep(G) of a finite group this specializes to Maschke's criterion.
-- Averaging over G splits the augmentation when |G| is invertible in k. For finite-dimensional
-- Hopf algebras the corrected criterion is semisimplicity iff ε(I) ≠ 0 for a nonzero left
-- integral I. The result below also covers finite-dimensional quasi-Hopf algebras.
#check QuasiBialgebra.IsQuasiHopf.semisimple_iff_counit_ne_zero

/-! ### §4.3. Semisimplicity of the unit object -/

-- Theorem 4.3.1 · p. 69. End(𝟙) in a multiring category is a finite product of copies of the
-- algebraically closed ground field. Biexactness rules out nonzero nilpotents. The
-- finite-dimensional algebra splits over an algebraically closed field, with no duality
-- assumption.
#check MultiringCategory.isReduced_end_tensorUnit
#check MultiringCategory.isSemisimpleRing_end_tensorUnit
#check MultiringCategory.exists_end_tensorUnit_algEquiv_pi

-- Corollary 4.3.2 · p. 69. In a multiring category the unit is a direct sum of pairwise
-- nonisomorphic indecomposables. Any finite-length unit decomposes into indecomposables. Distinct
-- summands have zero Hom groups between them by commutativity of End(𝟙).
#check HasFiniteLength.tensorUnit_decomposition
#check tensorUnit_summands_orthogonal

-- Exercise 4.3.3 · p. 69. Distinct unit summands tensor to zero, each squares canonically to
-- itself and is its own left and right dual. The first two assertions use orthogonality and the
-- unit subobject calculation.
#check tensorUnit_summands_orthogonal
#check MultiringCategory.isIso_whiskerLeft_unit_subobject

-- Remark 4.3.4 · p. 69. If 𝟙 = ⊕ᵢ 𝟙ᵢ, the blocks Cᵢⱼ = 𝟙ᵢ ⊗ C ⊗ 𝟙ⱼ decompose C. Products vanish for
-- mismatched inner indices. Diagonal blocks are ring categories, and taking duals exchanges the
-- indices.

-- Definition 4.3.5 · p. 69. The full subcategories cut out by left and right unit summands are the
-- components of C.
#check tensorUnitBlock

-- Exercise 4.3.6 · p. 69. Prove the block decomposition and product rules for the components of
-- Remark 4.3.4.

-- Remark 4.3.7 · p. 69. The component indices serve as objects of a bicategory, with hom-categories
-- Cᵢⱼ and composition given by tensoring.
#check Bicategory

-- Theorem 4.3.8 · p. 69. With left duals, the unit of a ring category is simple. In a multiring
-- category it is a direct sum of pairwise nonisomorphic simples. Both conclusions use EGNO left
-- duals, written RightRigidCategory in Mathlib. No semisimplicity or algebraic closure is
-- required.
#check RingCategory.simpleUnit
#check MultiringCategory.tensorUnit_decomposition

-- Corollary 4.3.9 · p. 70. The printed directions are reversed. For a nonzero X with a dual and
-- simple tensor unit, coevaluation out of the unit is a monomorphism and evaluation into the unit
-- is an epimorphism. This is the direction used in 4.3.10.
#check coevaluation_mono_evaluation_epi

-- Remark 4.3.10 · p. 70. An exact linear monoidal functor from a ring category with left duals to a
-- multiring category is faithful.

-- Exercise 4.3.11 · p. 70. For nonzero X ∈ Cᵢⱼ and Y ∈ Cⱼₖ in a multiring category with left duals
-- prove X ⊗ Y ≠ 0 and ℓ(X ⊗ Y) ≥ ℓ(X)ℓ(Y). In the ring case prove invertibles simple. In the
-- multiring case prove X ⊗ X* ≅ 𝟙 implies X is invertible.

-- Example 4.3.12 · p. 70. Pointwise tensor product on representations of the one-arrow quiver has
-- the indecomposable, nonsimple unit (k → k) given by the identity.

/-! ### §4.4. Absence of self-extensions of the unit object -/

-- Theorem 4.4.1 · pp. 70–71. In characteristic zero a finite ring category with simple
-- unit has Ext¹(𝟙,𝟙) = 0. On the projective cover, a nonsplit extension would give a nilpotent
-- endomorphism whose n-th power sends a top lift in V^⊗n to n! times the bottom.
#check IsProjectiveCover.exists_nilpotent_lift
#check UnitExtension.shortExact
#check UnitExtension.factors_bottom
#check UnitExtension.factorial_coefficient
#check UnitExtension.not_nilpotent
#check UnitExtension.split
#check exists_shortExact_of_ext_one
#check UnitExtension.ext_one_eq_zero

-- Corollary 4.4.2 · p. 71. In a finite ring category of characteristic zero whose only simple
-- object is the unit up to isomorphism, every object is a finite sum of units. Hom(𝟙,−)
-- gives a linear monoidal equivalence with Vec.
#check UnitExtension.sumOfUnits
#check UnitExtension.vecEquivalence
#check UnitExtension.vecEquivalenceMonoidal
#check UnitExtension.equivalentToVec

-- Remark 4.4.3 · p. 71. The representations of the cyclic group of order p over a field of
-- characteristic p give a counterexample in positive characteristic.

/-! ### §4.5. Grothendieck ring and Frobenius-Perron dimension -/

-- Lemma 4.5.1 · p. 72. Composition-factor multiplication on the free abelian group of simples of a
-- multiring category is associative. Composition factors give coordinates on the exact-sequence
-- quotient. This works for nonsplit extensions and infinitely many simple classes.
#check GrothendieckRing.coordinates
#check GrothendieckRing.compositionBasis
#check GrothendieckRing.compositionMul_single
#check GrothendieckRing.compositionMul_assoc
#check GrothendieckRing.compositionPositiveBasis

-- Definition 4.5.2 · p. 72. Tensor product gives the multiplication on the Grothendieck group. The
-- object presentation imposes exact-sequence, isomorphism, unit and tensor relations and has a
-- universal lifting map.
#check GrothendieckRing
#check GrothendieckRing.of_shortExact
#check GrothendieckRing.lift
#check grothendieckFusionEquiv

-- Remark 4.5.3 · p. 72. The coefficients [Xᵢ ⊗ Xⱼ : Xₖ] are the fusion rules. In the split
-- semisimple case they equal the dimensions of Hom(Xₖ, Xᵢ ⊗ Xⱼ).
#check GrothendieckRing.coordinates_count
#check GrothendieckRing.coordinates_hom
#check fusionMultiplicity
#check fusionMultiplicity_congr
#check fusionMatrix

-- Proposition 4.5.4 · p. 72. The Grothendieck ring of a ring category with left duals is a
-- transitive unital ℤ₊-ring. The class of the unit is a basis vector. Both transitivity conditions
-- use only the one-sided rigidity in the book.
#check GrothendieckRing.compositionPositiveBasis_isUnital
#check GrothendieckRing.compositionPositiveBasis_isTransitive

-- With the finiteness assumption from the correction on p. 72, a ring category with left
-- duals has a finite-rank transitive unital Grothendieck ring. Hence §3.3 supplies FP
-- dimensions and a regular object.

-- Example 4.5.5 · p. 72. For finite G, the left regular representation tensored with V is dim(V)
-- copies of itself, and FPdim(V) is ordinary vector-space dimension. For the trivial group this
-- can be calculated directly: the fusion matrix of a finite-dimensional space is the scalar matrix
-- of its dimension.
#check FiniteVectorSpaces.fusionMatrix_eq_finrank
#check FiniteVectorSpaces.fusionFPDim_eq_finrank

-- Remark 4.5.6 · p. 72. A quasi-tensor functor induces a unital positive Grothendieck-ring map. The
-- lifting property checks the exact-sequence and tensor-product equations.
#check GrothendieckRing.lift_of
#check QuasiTensorStructure.grothendieckMap_of

-- Proposition 4.5.7 · p. 73. When the source and target tensor categories have finitely many
-- simple classes, a quasi-tensor functor preserves FP dimensions. Exactness and the unit and
-- tensor isomorphisms suffice. Finite simple rank is required on both sides, without
-- semisimplicity.
#check QuasiTensorStructure.grothendieckMap
#check QuasiTensorStructure.fpDim_map

-- Remark 4.5.8 · p. 73. The finite-simple-class condition matters for FPdim preservation. Block
-- decomposition categorifies the Peirce decomposition.

-- Exercise 4.5.9 · p. 73. In a finite tensor category prove X is invertible if and only if
-- FPdim(X) = 1.

/-! ### §4.6. Deligne’s tensor product of tensor categories -/

-- Proposition 4.6.1 · p. 73. The Deligne product of multiring categories is multiring.
-- Ring, multitensor and tensor structures pass to the product. Extend multiplication on
-- exterior pairs in both variables. Uniqueness transports the pentagon and triangle, and
-- 1.11.2 gives exactness. Dualize an exterior presentation to obtain duals by kernels.
#check DeligneTensorProduct.liftPair
#check DeligneTensorProduct.multiplicationIso
#check DeligneTensorProduct.productAssociator
#check DeligneTensorProduct.productPentagon
#check DeligneTensorProduct.productTriangle
#check DeligneTensorProduct.productMonoidal
#check DeligneTensorProduct.productExteriorMonoidal
#check DeligneTensorProduct.productMultiring
#check DeligneTensorProduct.productRing
#check DeligneTensorProduct.exists_exterior_presentation
#check MultiringCategory.leftDual_of_presentation
#check MultiringCategory.rightDual_of_presentation
#check DeligneTensorProduct.productRigid
#check DeligneTensorProduct.productMultitensor
#check DeligneTensorProduct.productTensor
#check MultiringCategory.tensorBilinear
#check DeligneTensorProduct.tensorLift
#check DeligneTensorProduct.tensorLiftIso
#check DeligneTensorProduct.mapFunctors
#check DeligneTensorProduct.mapFunctorsIso
#check DeligneTensorProduct.factorwiseMultiplication
#check DeligneTensorProduct.factorwiseMultiplicationIso
#check DeligneTensorProduct.multiplicationOnPairsIso
#check DeligneTensorProduct.ofMultifusionExteriorIso
#check DeligneTensorProduct.ofMultifusionExteriorIso_isMonoidal

-- Corollary 4.6.2 · p. 73. Deligne products preserve the respective tensor, multitensor,
-- fusion and multifusion conditions. In the semisimple cases, exterior pairs of simples
-- exhaust the simple classes of the product.
#check DeligneTensorProduct.productMultitensor
#check DeligneTensorProduct.productTensor
#check DeligneTensorProduct.productMultifusion
#check DeligneTensorProduct.productFusion
#check DeligneTensorProduct.multifusionProductCategory
#check DeligneTensorProduct.ofMultifusionMatrix
#check DeligneTensorProduct.ofMultifusionExteriorMonoidal
#check DeligneTensorProduct.fusionProductCategory
#check DeligneTensorProduct.ofFusion
#check DeligneTensorProduct.fusionProduct_globalFPDim

/-! ### §4.7. Quantum traces, pivotal and spherical categories -/

-- Definition 4.7.1 · p. 73. Closing the map to the double dual with evaluation and coevaluation
-- gives a quantum trace in End(𝟙). The formulas distinguish left and right.
#check leftQuantumTrace
#check rightQuantumTrace

-- Remark 4.7.2 · p. 74. The scalar algebra equivalence reads either trace as an element of k in a
-- tensor category.
#check TensorCategory.unitEndEquiv

-- Proposition 4.7.3 · p. 74. Dualizing exchanges left and right traces, direct sums add traces,
-- and cyclic permutation applies the double dual to the moved map. In a tensor category, traces
-- multiply under tensor products. Both traces apply to arbitrary maps into the appropriate double
-- dual, without a chosen pivot. The nested tensor formulas give ordinary multiplication when the
-- inner trace is scalar, as it is in a tensor category.
#check leftQuantumTrace_eq_rightQuantumTrace_mate
#check rightQuantumTrace_eq_leftQuantumTrace_mate
#check leftQuantumTrace_biproduct
#check rightQuantumTrace_biproduct
#check FusionCenter.leftQuantumTrace_cyclic
#check rightQuantumTrace_cyclic
#check leftQuantumTrace_tensor_nested
#check rightQuantumTrace_tensor_nested
#check leftQuantumTrace_tensor
#check rightQuantumTrace_tensor

-- Exercise 4.7.4 · p. 74. Prove the quantum trace identities in Proposition 4.7.3 for both choices
-- of duality. See the preceding checks.
#check leftQuantumTrace_tensor
#check rightQuantumTrace_tensor

-- Proposition 4.7.5 · p. 74. Quantum trace splits as the sum of the traces on a stable subobject
-- and its quotient, on both the left and right. The induced quotient map exists uniquely. Both
-- trace identities hold for nonsplit short exact sequences in any abelian rigid monoidal category
-- with biadditive tensor product.
#check leftQuantumTrace_of_stable
#check rightQuantumTrace_of_stable
#check leftQuantumTrace_shortExact
#check rightQuantumTrace_shortExact
#check PivotalStructure.dim_shortExact

-- Exercise 4.7.6 · p. 74. Prove additivity for a stable subobject and the quotient as in
-- Proposition 4.7.5.
#check leftQuantumTrace_shortExact
#check rightQuantumTrace_shortExact

-- Definition 4.7.7 · p. 74. A pivotal structure gives an identity-to-double-dual natural
-- isomorphism compatible with the canonical tensor comparison.
#check PivotalStructure
#check doubleDualTensor

-- Definition 4.7.8 · p. 74. A category is pivotal when a pivotal structure is specified. Existence
-- alone is a proposition. The chosen structure is available as PivotalCategory.pivotal.
#check PivotalCategory
#check PivotalCategory.pivotal
#check AdmitsPivotalStructure

-- Exercise 4.7.9 · p. 74. For a pivotal structure a, show a on V* is the inverse of the dual of a
-- on V. Applying this twice identifies a on V** with the double dual of a on V.

-- Example 4.7.10 · p. 74. Finite vector spaces, group-graded spaces and finite-dimensional
-- representations have their usual pivotal maps to the double dual.
#check Module.evalEquiv

-- Definition 4.7.11 · p. 74. The left trace of the pivotal map on X gives its pivotal dimension.
#check PivotalStructure.dim
#check PivotalStructure.leftTrace_id

-- Proposition 4.7.12 · p. 74. Pivotal dimension defines a ring character on the Grothendieck ring.
-- Additivity on every short exact sequence gives the character on the exact Grothendieck ring.
-- Neither finite rank nor semisimplicity is required.
#check PivotalStructure.dim_shortExact
#check PivotalStructure.dim_tensor
#check PivotalStructure.dim_unit
#check PivotalStructure.character
#check PivotalStructure.character_of

-- Corollary 4.7.13 · p. 75. Pivotal dimensions in a finite tensor category are integral over the
-- image of ℤ in k. The basis of simple classes makes the Grothendieck ring finite over ℤ. The
-- character preserves integrality. Finitely many simple classes suffice even without enough
-- projectives.
#check GrothendieckRing.compositionBasis
#check PivotalStructure.dim_isIntegral

-- Definition 4.7.14 · p. 75. A spherical structure is a pivotal structure satisfying dim(X) =
-- dim(X*) for every X. Mathlib writes the chosen dual Xᘁ.
#check PivotalStructure.IsSpherical
#check SphericalCategory.dim_dual

-- Theorem 4.7.15 · p. 75. In a spherical tensor category, the two pivotal traces agree on every
-- endomorphism. Subtract an eigenvalue from the endomorphism. The remaining map has proper image,
-- so cyclicity reduces both traces to an object of smaller length. This works over an
-- algebraically closed field without assuming semisimplicity.
#check PivotalStructure.rightTrace_cyclic
#check PivotalStructure.isTraceSpherical_of_locallyFinite
#check PivotalStructure.isTraceSpherical_iff_of_locallyFinite

-- Exercise 4.7.16 · p. 75. When nonempty, pivotal structures form a torsor under Aut⊗(id). Fixing
-- a spherical structure a, the spherical structures form a torsor under the subgroup of η with
-- η²_X = id_X on each simple X of nonzero a-dimension. The restriction to nonzero dimension is
-- essential.

/-! ### §4.8. Semisimple multitensor categories -/

-- Proposition 4.8.1 · p. 76. The two duals of every object of a semisimple multitensor
-- category are isomorphic, and the object is isomorphic to its double dual.
#check semisimple_leftDual_iso_rightDual
#check semisimple_iso_doubleDual

-- Remark 4.8.2 · p. 76. The isomorphism between the two duals can fail without semisimplicity. See
-- 7.19.5.

-- Question 4.8.3 · p. 76. As posed in this edition, does every semisimple tensor category admit a
-- pivotal structure? Does it admit a spherical structure? These existence predicates can be
-- applied separately to any such category. The criterion concerns complex fusion categories.
-- Existence on a cover does not supply a pivot on the original category.
#check AdmitsPivotalStructure
#check AdmitsSphericalStructure
#check IntrinsicSphericalization.spherical_iff_saturated_tensor

-- Proposition 4.8.4 · p. 76. In a semisimple tensor category let a : V ≅ V** with V simple.
-- Both Trᴸ(a) and Trᴿ(a⁻¹) are nonzero. Apply the second check at V**, identifying its
-- opposite double dual with V. This uses the inverse as in the correction to (4.9).
#check leftQuantumTrace_ne_zero_of_semisimple
#check rightQuantumTrace_ne_zero_of_semisimple

-- Remark 4.8.5 · p. 76. In characteristic p the defining p-dimensional simple representation of
-- GLₚ(𝔽ₚ) has ordinary trace of the identity zero. This illustrates the semisimplicity hypothesis
-- on the category.

/-! ### §4.9. Grothendieck rings of semisimple tensor categories -/

-- Proposition 4.9.1 · p. 76. The Grothendieck ring of a semisimple multitensor category is based,
-- and unital based for a tensor category. The finite cases give multifusion and fusion rings
-- respectively. The based ring uses categorical duals and the Hom pairing at arbitrary simple
-- rank. Finiteness of the simple classes is used only for the multifusion and fusion conclusions.
#check GrothendieckRing.semisimpleBasedRingData
#check GrothendieckRing.semisimpleBasedRingData_isUnital
#check GrothendieckRing.semisimpleBasedRingData_isMultifusion
#check GrothendieckRing.semisimpleBasedRingData_isFusion

-- Remark 4.9.2 · p. 77. Without semisimplicity, the unit can occur more than once in X ⊗ X* for
-- simple X, as for the two-dimensional simple of S₃ in characteristic two.
#check fusionMultiplicity_unit

-- Example 4.9.3 · p. 77. For sl₂ over ℂ, Vᵢ ⊗ Vⱼ contains each of Vᵢ₊ⱼ, Vᵢ₊ⱼ₋₂, …, V|ᵢ₋ⱼ| once.

-- Equations (4.12)–(4.13) use the multiplicity spaces Hᵏᵢⱼ = Hom(Xₖ,Xᵢ ⊗ Xⱼ).
-- For fixed input and output simples the associator identifies the two direct sums
-- over intermediate simples. Each block from a left path to a right path is a 6j-symbol.
-- Here is the finite-label, basis-dependent version with multiplicities.
#check FusionMultiplicity.Path
#check FusionMultiplicity.Rules.Recoupling.F
#check FusionMultiplicity.Rules.assocHom_pure

-- Example 4.9.4 · p. 77. The source and target of an sl₂ associator entry are both nonzero
-- exactly when (i₁,i₂,j), (j,i₃,i₄), (i₁,l,i₄), (i₂,i₃,l) satisfy the triangle inequalities
-- and have even perimeter. These are faces of an abstract tetrahedron. No geometric realization
-- is assumed, nor does admissibility force the numerical entry to be nonzero.

-- Exercise 4.9.5 · p. 78. Write the pentagon identity entrywise in 6j-symbols. For Rep(sl₂(ℂ))
-- this gives the Elliott–Biedenharn relation. The check gives the finite matrix identity.
#check FusionMultiplicity.Rules.Recoupling.pentagon

-- Example 4.9.6 · p. 78. For Rep(U_q(sl₂)) with q not a root of unity, the associator entries are
-- called q-Racah coefficients or quantum 6j-symbols. The erratum reclassifies this item as an
-- example. The following level-k Racah formula is a root-of-unity counterpart only.
#check SlTwo.racahF
#check SlTwo.racahF_supported

-- Equation (4.14) records evaluation and coevaluation as dual vectors and vectors in the
-- multiplicity spaces for unit summands. Together with the 6j-symbols they satisfy polynomial
-- equations coming from the pentagon, triangle and duality identities.

/-! ### §4.10. Categorification of based rings -/

-- Definition 4.10.1 · p. 78. A categorification identifies the distinguished basis with the
-- simple classes of a semisimple multitensor category. The based ring can have arbitrary rank.
#check Categorification
#check fusionCategorification

-- Remark 4.10.2 · p. 78. Choosing bases of the multiplicity spaces expresses categorification as
-- solving the associator and rigidity equations modulo changes of basis.

-- Proposition 4.10.3 · p. 78. Categorifications of the group basis of ℤ[G], with its labels fixed,
-- correspond to H³(G,kˣ) via twisted G-graded vector spaces. The correction to 4.10.1 allows
-- arbitrary G. Each object has finite support. Multiplicities transport the associator to
-- a cocycle, and a label-preserving equivalence fixes the class by the argument of §2.6.
#check GrothendieckRing.iso_of_eq_simple
#check Categorification.groupRingUnitIso
#check Categorification.groupRingMulIso
#check Categorification.groupRingDualIso
#check Categorification.groupRingEquiv
#check SimpleClass.finite_multiplicity_support
#check SimpleClass.gradedEquivalence
#check PointedFusionCategory.gradedPresentationWithLabels
#check PointedFusionCategory.reconstructWithLabels
#check TwistedGradedVec.categorification
#check TwistedGradedVec.categorification_basis
#check TwistedGradedVec.equivalent_preserving_lines_iff
#check TwistedGradedVec.model_equivalent_iff
#check Categorification.SemisimpleModel.existsUnique_groupRingModel
#check Categorification.groupRingClassification
#check Categorification.groupRingClassification_model

-- Remark 4.10.4 · p. 78. Forgetting the labels also divides by the action of Out(G).
#check TwistedGradedVec.equivalent_iff_groupIso_cohomologyClass
#check TwistedGradedVec.equivalent_iff_outerOrbit

-- Example 4.10.5 · p. 79. For the Tambara–Yamagami ring, gX = Xg = X and X² is the sum of the
-- elements of G, so FPdim(X) = √|G|. The complex categorifications require abelian G, a
-- nondegenerate symmetric bicharacter and a choice of sign.
#check CatLib.TambaraYamagami.FusionRing.ofGrp_mul_dualityElem
#check CatLib.TambaraYamagami.FusionRing.dualityElem_sq
#check CatLib.TambaraYamagami.fpDim_eq
#check CatLib.TambaraYamagami.dimension_duality
-- For the normalized recoupling coefficients, the pentagon characterizes the parameter pairs.
#check CatLib.TambaraYamagami.pentagon_iff

-- Example 4.10.6 · p. 79. The level-k sl₂ Verlinde ring truncates Clebsch–Gordan at the upper wall.
-- In VᵢVⱼ the summands Vᵢ₊ⱼ₋₂ₗ run from l = max(i+j−k,0) to min(i,j).
#check SlTwo.fusion
#check SlTwo.table_laws

-- Exercise 4.10.7 · p. 79. For the level-k sl₂ Verlinde ring show FPdim(Vⱼ) = [j+1]_q with q =
-- exp(πi/(k+2)). The quantum integer is expressed by its real sine quotient.
#check SlTwo.fpDim_eq
#check SlTwo.qNumber_succ
#check SlTwo.qdim_eq_div_sin

-- Even labels span a subring. At level 3 this gives the Yang–Lee basis 1,X with X² = 1 + X
-- and FPdim(X) = (1 + √5)/2. The non-categorifiability over ℂ of X² = 1 + nX for n > 1
-- is an additional claim from [Os2]. The rank-two classification proves that bound.
#check SlTwo.evenWeight_closed
#check RankTwo.fibonacci_categoryTable
#check RankTwo.Presentation.coefficient_le_one
#check RankTwo.classification

-- Remark 4.10.8 · p. 79. A skeletal presentation does not by itself make the identity an
-- associator. Naturality still imposes equations on maps.

/-! ### §4.11. Tensor subcategories -/

-- Definition 4.11.1 · p. 80. A full tensor subcategory contains the unit and is closed under
-- subquotients, tensor products and duals. Its additive structure includes finite direct sums.
#check IsTensorSubcategory

-- Exercise 4.11.2 · p. 80. Classify tensor subcategories of Vec_G^ω by subgroups via support. For
-- finite G over an algebraically closed field of characteristic zero, classify those of Rep(G) by
-- normal N, via representations of G/N.

-- Lemma 4.11.3 · p. 80. For every simple object X some strictly positive tensor power of X
-- admits a nonzero map from the tensor unit.
#check exists_tensorPower_from_unit

-- Corollary 4.11.4 · p. 80. A nonzero full abelian subcategory closed under subquotients
-- and tensor products contains the unit and both duals of every object it contains.
#check isTensorSubcategory_of_subquotients_tensor

/-! ### §4.12. Chevalley property of tensor categories -/

-- Theorem 4.12.1 · p. 81. In characteristic zero, the tensor product of two simple
-- finite-dimensional representations of any group or Lie algebra is semisimple.
-- The Lie proof applies Weyl's theorem to the joint traceless image and descends
-- a projection from the algebraic closure. For groups, use the Lie stabilizer of
-- a subrepresentation. Its equivariant projection has finite orbit by differentiation
-- of matrix coefficients. Averaging over this orbit gives a group-equivariant splitting.
#check RepresentationTheory.chevalley_group
#check RepresentationTheory.chevalley_lie
#check RepresentationTheory.chevalley_lie_of_semisimple
#check LieTheory.completelyReducible_baseChange
#check LieTheory.completelyReducible_of_baseChange
#check RepresentationTheory.tensorStabilizer
#check RepresentationTheory.semisimple_of_normalized_action
#check RepresentationTheory.FunctionTangent.finite_conjugates_of_commute
#check RepresentationTheory.exists_complement_of_finite_orbit
#check RepresentationTheory.semisimple_envelope_iff
#check RepresentationTheory.reductive_envelope
#check LieTheory.weyl_complete_reducibility
#check RepresentationTheory.chevalley_lie_of_triangularizable
#check RepresentationTheory.semisimple_iff_of_span_eq
#check RepresentationTheory.chevalley_group_of_finite_image
#check RepresentationTheory.chevalley_group_of_commute
#check RepresentationTheory.chevalley_group_of_unitary
#check RepresentationTheory.scalar_action_of_solvable_ideal
#check RepresentationTheory.tensor_scalar_action_of_solvable_ideal
#check RepresentationTheory.lieTensorSubmoduleEquiv
#check RepresentationTheory.chevalley_lie_of_solvable

-- Lemma 4.12.2 · p. 81. A Zariski-closed subgroup of GL(V) acting completely reducibly
-- on V is reductive. Use the book's algebraically closed field in any characteristic.
-- The connected unipotent radical is the greatest connected closed normal unipotent
-- subgroup. The fixed-vector argument rules out even abstract normal unipotent subgroups.
#check UnitGroup.zariski
#check UnitGroup.IsZariskiClosed
#check UnitGroup.IsUnipotentRadical
#check UnitGroup.IsReductive
#check RepresentationTheory.reductive_of_semisimple
#check RepresentationTheory.normalInvariants
#check RepresentationTheory.isTrivial_of_irreducible_of_normal_fixed
#check RepresentationTheory.isTrivial_of_semisimple_of_normal_fixed
#check RepresentationTheory.exists_nonzero_fixed_of_unipotent
#check RepresentationTheory.isTrivial_of_semisimple_of_normal_unipotent
#check RepresentationTheory.eq_bot_of_faithful_of_normal_unipotent

-- Definition 4.12.3 · p. 81. The Chevalley property requires semisimple objects to form a tensor
-- subcategory.
#check HasChevalleyProperty
#check MultifusionCategory.hasChevalleyProperty

-- Proposition 4.12.4 · p. 81. A tensor category whose simple objects are all invertible has the
-- Chevalley property. Invertibility of the simples suffices. Closure under subquotients uses the
-- finite length of objects, without semisimplicity of the ambient category.
#check IsPointedTensorCategory.hasChevalleyProperty
#check PointedTensorCategory.hasChevalleyProperty

-- Remark 4.12.5 · p. 81. Tensor categories satisfying this invertibility hypothesis are called
-- pointed.
#check IsPointedTensorCategory
#check PointedTensorCategory
#check PointedFusionCategory

-- Proposition 4.12.6 · pp. 81–82. With the Chevalley property, the Loewy length of X ⊗ Y
-- is at most Lw(X) + Lw(Y) − 1, and Cᵢ ⊗ Cⱼ lies in Cᵢ₊ⱼ. Modulo the preceding target
-- layer, the map on each pair of layers factors through the tensor of successive quotients.
-- This source is semisimple, so its image lies in the socle of the target quotient.
#check IsSocle.factors
#check shortExact_pullback_cokernel
#check tensor_quotient_desc
#check HasChevalleyProperty.tensor_step
#check IsSocleLayer.tensor_factors
#check IsSocleLayer.tensor_top
#check HasChevalleyProperty.loewyLength_tensor_le
#check HasChevalleyProperty.tensor_mem_coradical

-- Remark 4.12.7 · p. 82. The bound on pairs of simples suffices for the Chevalley property.
#check simple_leftDual_of_simple
#check simple_rightDual_of_simple
#check IsFiniteSemisimple.duals
#check hasChevalleyProperty_iff_simple_tensor
#check loewyLength_le_one_iff
#check hasChevalleyProperty_iff_loewyLength_simple_tensor_le

-- Exercise 4.12.8 · p. 82. Over a field of characteristic p > 0 and for G finite, prove Repₖ(G)
-- has the Chevalley property exactly when G has a normal Sylow p-subgroup.

/-! ### §4.13. Groupoids -/

-- A groupoid has invertible arrows. For a finite object set, vector spaces graded by its arrows
-- carry convolution indexed by composable factorizations. A one-object groupoid recovers group
-- grading. In the pair groupoid of a set there is one arrow between each pair of objects.
-- An action gives the transformation groupoid with arrows x → gx. In the graded category
-- both duals have component (V_(g⁻¹))* at g, including the vector-space dual omitted on p. 82.
#check Groupoid
#check SingleObj

-- The unit has one summand per object of the groupoid. Thus the graded category is tensor
-- exactly in the one-object case, and its (x,y) block is graded by arrows from y to x.

-- Exercise 4.13.1 · p. 83. Choose representatives xᵢ of the components of a finite groupoid. Show
-- its graded category is noncanonically monoidally equivalent to the direct sum of matrix
-- categories over Vec_{Aut(xᵢ)}, of sizes the component cardinalities.

-- Remark 4.13.2 · p. 83. Banded infinite matrices of finite-dimensional vector spaces illustrate
-- why the finite-length requirement on a multitensor category matters.

-- Exercise 4.13.3 · p. 83. For a finite pair groupoid identify invertible classes with
-- permutations of its objects. For the Jacobi matrices of Remark 4.13.2 show that one-sided
-- invertibility as in Exercise 4.3.11(4) need not imply invertibility.

/-! ### §4.14. The adjoint subcategory and universal grading -/

-- Definition 4.14.1 · p. 83. A Serre subcategory is closed under subobjects, quotients and
-- extensions. In a finite-length category it is determined by the simple classes it contains.
#check ObjectProperty.IsSerreClass

-- A grading is a decomposition into components C_g with C_g ⊗ C_h ⊆ C_gh.
-- The neutral component is a tensor subcategory and C is its extension. A trivial grading
-- has only that component, and a faithful grading has every component nonzero.
-- For semisimple C this is equivalent to grading the simple basis of Gr(C).

-- Definition 4.14.2 · p. 84. Throughout this section C is semisimple, as specified in the
-- authors’ correction on p. 83. Its simple classes may form an infinite set. Grading their
-- product rules gives homogeneous full subcategories via simple support.
#check SemisimpleGrading
#check SemisimpleGrading.component
#check SemisimpleGrading.component_rep_iff
#check SemisimpleGrading.component_tensor
#check semisimpleUniversalGradingGroup
#check semisimpleUniversalGrading_lift

-- Proposition 4.14.3 · p. 84. Tensor automorphisms of the identity form the character group
-- of U(C). Evaluate on each simple using Schur’s lemma. A nonzero map L ⟶ X ⊗ Y forces the
-- product rule for the scalars. In the reverse direction extend on simple summands and
-- check the monoidal law on pairs of simples.
#check TensorIdentityAut.simpleScalar_spec
#check TensorIdentityAut.simpleScalar_tensor
#check TensorIdentityAut.character_degree
#check TensorIdentityAut.ofCharacter_app
#check TensorIdentityAut.characterEquiv
#check TensorIdentityAut.characterEquiv_spec

-- Remark 4.14.4 · p. 84. Every component of the universal grading occurs.
#check semisimpleUniversalGrading_faithful

-- Definition 4.14.5 · p. 84. The adjoint tensor Serre subcategory is generated by X ⊗ X* for simple
-- X.
#check adjointSubcategory
#check semisimple_adjointSubcategory_support
#check semisimpleUniversalGrading_neutral

-- Example 4.14.6 · p. 84. For representations of a finite group G, the adjoint category consists of
-- the representations factoring through G/Z(G). The same holds for reductive complex algebraic
-- groups.

-- Proposition 4.14.7 · p. 84. Serre tensor subcategories containing the adjoint subcategory
-- correspond to subgroups of U(C). The support of such a subcategory contains the entire
-- component of each degree it meets. The inverse takes the sums of simples in those degrees.
#check BasedRingData.mem_of_universalDegree_eq
#check BasedRingData.gradingSubgroupOrderIso
#check gradingSupportOrderIso
#check gradingSubcategoryOrderIso
#check mem_gradingSubcategoryOrderIso
#check mem_gradingSubcategoryOrderIso_iff
#check gradingSubcategoryOrderIso_symm_val

-- Corollary 4.14.8 · p. 85. Equivalence classes of faithful gradings correspond to the
-- subcategories of 4.14.7 whose subgroups are normal. The maps take the neutral component
-- and the universal quotient grading trivial on that subcategory. Every faithful grading,
-- even with a group in a larger universe, is equivalent to one such quotient grading.
#check PositiveBasis.Grading.equivalent_iff_ker_eq
#check BasedRingData.equivalent_quotientGrading
#check BasedRingData.faithfulGradingClassesEquiv
#check faithfulGradingClassification
#check faithfulGradingClassification_neutral
#check faithfulGradingClassification_symm
#check quotientGrading_universal_on_subcategory

-- Remark 4.14.9 · p. 85. If the Grothendieck ring is commutative then U(C) is abelian.
#check BasedRingData.universalGradingGroup_isMulCommutative
#check BasedRingData.gradingSubgroup_normal

-- Definition 4.14.10 · p. 85. When the Grothendieck ring is commutative, the commutator of K is
-- generated by the simples X with X ⊗ X* in K.
#check commutatorSubcategory

-- Remark 4.14.11 · p. 85. Taking commutators commutes with forming the based Grothendieck ring. In
-- a faithful finite fusion grading all components have equal FP dimension.
#check semisimple_commutatorSubcategory_support
#check BasedRingData.componentFPDim_eq_neutral

-- Definition 4.14.12 · p. 85. Starting at C and iterating adjoints defines its upper central
-- series.
#check tensorUpperCentral
#check semisimple_tensorUpperCentral_support

-- Example 4.14.13 · p. 85. For Rep(G), term n consists of representations factoring through the
-- quotient by the nth group-theoretic upper center.
#check Subgroup.upperCentralSeries

-- Definition 4.14.14 · p. 85. Nilpotence means the series reaches Vec. Its first such index is the
-- nilpotency class.
#check IsNilpotentFusion

-- Remark 4.14.15 · p. 85. Nilpotence of a semisimple tensor category is equivalent to nilpotence of
-- its based Grothendieck ring. The two series reach the trivial term at the same indices.
#check semisimple_tensorUpperCentral_trivial_iff
#check semisimple_nilpotent_iff_basedRing

-- Remark 4.14.16 · p. 86. Equivalently there is a tower from Vec by faithful group extensions. If
-- every grading group is cyclic one obtains cyclic nilpotence.

-- Remark 4.14.17 · p. 86. Rep(G) for a finite group is nilpotent precisely when G is nilpotent.

-- Exercise 4.14.18 · p. 86. Prove nilpotence descends to Serre tensor subcategories and to targets
-- of dominant tensor functors.

/-! ### §4.15. Equivariantization of tensor categories -/

-- Definition 4.15.1 · p. 86. A coherent action by tensor autoequivalences gives a strong
-- monoidal forgetful functor. A tensor category stays tensor. For a fusion category and
-- finite G, the fusion conclusion holds whenever the group order is invertible in k.
-- For a multitensor category the corrected criterion for a simple equivariant unit is
-- transitivity on the simple unit summands. This criterion allows any acting group.
-- The simple-unit equivalence works over any field. Over the algebraically closed
-- field of the book it also characterizes when equivariantization is tensor.
#check TensorGroupAction
#check EquivariantObject.tensorObj
#check EquivariantObject.associatorIso
#check EquivariantObject.forget
#check EquivariantObject.isMultitensorCategory
#check EquivariantObject.forget_isTensorFunctor
#check EquivariantObject.TransitiveOnSummands
#check EquivariantObject.simpleUnit_iff_transitive
#check EquivariantObject.isTensorCategory_iff_transitive
#check EquivariantObject.isTensorCategory
#check EquivariantObject.finiteTensor
#check EquivariantObject.isFusion

-- Example 4.15.2 · p. 86. Equivariantizing Vec by the trivial G-action gives the representation
-- category of G.
#check Rep

-- Exercise 4.15.3 · p. 86. For N normal in G, construct an action of G/N on Rep(N) whose
-- equivariantization is equivalent to Rep(G).

-- Example 4.15.4 · p. 86. Equivariantization of G-graded vector spaces by conjugation gives their
-- Drinfeld center.
#check Center

-- Definition 4.15.5 · pp. 86–87. For finite G acting on a tensor category C, the crossed
-- product has abelian category C ⊠ Vec_G. Its multiplication sends (X,g),(Y,h) to
-- (X ⊗ T_g(Y), gh), with unit (𝟙,e). The grading has components C ⊗ (𝟙,g) and neutral
-- component C. The following graded-family construction proves (4.22) and gives the
-- homogeneous constraints. The full coherence proof and comparison with the Deligne
-- product are separate.
#check CrossedProduct.single
#check CrossedProduct.tensor
#check CrossedProduct.unit
#check CrossedProduct.singleTensorSingleIso
#check CrossedProduct.associator
#check CrossedProduct.leftUnitor
#check CrossedProduct.rightUnitor

-- Example 4.15.6 · p. 87. The crossed product of Vec with the trivial action of G is the category
-- of G-graded spaces. For trivial action the summand indexed by g in degree t is
-- X_g ⊗ Y_(g⁻¹t), as in (2.17). The comparison of monoidal categories remains open here.
#check CrossedProduct.summand
#check GradedVec.convolutionι

-- Remark 4.15.7 · p. 87. The crossed product and equivariantization are dual relative to a module
-- category. See 7.12.19.

-- Remark 4.15.8 · p. 87. A lift of g ∈ G_X specifies an isomorphism T_g X ≅ X. The
-- multiplicity representation on Hom(X,Forg Y) uses its inverse, so we embed λ by λ⁻¹
-- times the unit comparison to obtain central weight one. The central extension and the
-- action are constructed here. For finite G and simple Y, a nonzero multiplicity space
-- is irreducible in arbitrary characteristic. The full bijection remains separate.
#check CategoricalGroupAction.mem_simpleStabilizer_iff
#check CategoricalGroupAction.StabilizerLift
#check CategoricalGroupAction.StabilizerLift.groupExtensionOfSplit
#check CategoricalGroupAction.StabilizerLift.groupExtension
#check CategoricalGroupAction.StabilizerLift.groupExtension_central
#check CategoricalGroupAction.StabilizerLift.multiplicityRepresentation_apply
#check CategoricalGroupAction.StabilizerLift.multiplicityRepresentation_scalar
#check CategoricalGroupAction.StabilizerLift.multiplicityRepresentation_irreducible

-- Proposition 4.15.9 · p. 87. For finite G as in 4.15.5, in the finite-simple-rank setting
-- of 4.5.7, the corresponding simple Y satisfies FPdim(Y) = dim(V)[G:G_X]FPdim(X).
-- Forgetting preserves FPdim. The carrier of Y is a semisimple quotient of Ind X.
-- All classes in the orbit of X have multiplicity dim Hom(X,Forg Y) over the book’s
-- algebraically closed field. No restriction on the characteristic is needed.
#check EquivariantObject.finiteSimpleClasses
#check EquivariantObject.compositionFPDim_act
#check EquivariantObject.compositionFPDim_forget
#check EquivariantObject.semisimple_obj_of_simple
#check EquivariantObject.exists_nonzero_iff_orbit
#check EquivariantObject.finrank_hom_act_obj
#check CategoricalGroupAction.simpleOrbit_ncard
#check EquivariantObject.card_decomposition_mul_finrank_end
#check EquivariantObject.compositionFPDim_simple_mul_finrank_end
#check EquivariantObject.compositionFPDim_simple
#check EquivariantObject.compositionFPDim_of_stabilizerRepresentation

/-! ### §4.16. Multitensor categories over arbitrary fields -/

-- Over an arbitrary field a simple object may split after scalar extension. Splitness says that each
-- simple has exactly scalar endomorphisms. For multifusion categories the resulting weak based
-- weights are the dimensions of those division algebras.
#check IsSplit
#check split_of_isAlgClosed
#check WeakBasedRingData
-- For example the real rotation plane of C₃ splits over ℂ. For finite-group representations
-- splitness means every absolutely irreducible representation is defined over the base field.
-- The cited result [EtG10] for b² = n·1 allows exactly n = 4^m over some characteristic-zero
-- field and restricts n to 1 or 4 over global fields and ℝ. This classification remains open
-- here. Over a commutative ring the split equations use free multiplicity spaces, invertible
-- recoupling matrices and duality data. The finite recoupling equations make sense over rings.
#check FusionMultiplicity.Rules.Recoupling

/-! ### §4.17. Bibliographical notes -/

-- The notes give sources for tensor functors, quantum traces, categorification, and gradings.

end Chapter04

end books.Etingof_Tensor_Categories
