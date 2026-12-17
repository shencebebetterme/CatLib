/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 19:14:56 +08:00
-/
module

public import CatLib.TensorCategory.ProjectiveSocle
public import CatLib.TensorCategory.Equivariantization.Dimension
public import CatLib.HopfAlgebra.QuasiRep.GlobalDimension
public import CatLib.TensorCategory.IntegralFiber.Classification
public import CatLib.HopfAlgebra.GroupLikeOrder
public import CatLib.TensorCategory.CanonicalImageDimension
public import CatLib.TensorCategory.Distinguished.DoubleDual
public import CatLib.HopfAlgebra.QuasiRep.Unimodular

public import CatLib.TensorCategory.CartanDegenerate
public import CatLib.TensorCategory.DominantEquivalence
public import CatLib.TensorCategory.ImageDimension
public import CatLib.TensorCategory.InjectiveDimension
public import CatLib.TensorCategory.RegularImageConsequences
public import CatLib.TensorCategory.RegularProjective
public import CatLib.FusionCategory.Dimension.Lagrange
public import CatLib.FusionCategory.Witt.Uniqueness
public import CatLib.FusionRing.Dimension.FPDimFunctoriality
public import Mathlib.RingTheory.Bialgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.GroupLike

public import CatLib.CategoryTheory.Abelian.QuasiFrobeniusDimension
public import CatLib.HopfAlgebra.GroupAlgebraIntegral
public import CatLib.HopfAlgebra.Taft.Integrals
public import books.Etingof_Tensor_Categories.Reading.FiniteTensorStatements
public import CatLib.Models.FiniteVectorSpaces.Dimension

namespace books.Etingof_Tensor_Categories

open CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ## Chapter 6. Finite tensor categories -/

section Chapter06

open CategoryTheory MonoidalCategory

/-! ### §6.1. Properties of projective objects -/

-- Section 6.1 assumes a finite multitensor category C. The simple class i labels its indecomposable projective cover Pᵢ. Formula (1.7)
-- computes [X : i] from Hom(Pᵢ,X) for every composition series in a split category.
#check FiniteMultitensorCategory
#check FiniteTensorCategory
#check SimpleProjectiveCovers.choose
#check IsProjectiveCover.indecomposable
#check SimpleProjectiveCovers.multiplicity_congr
#check SimpleProjectiveCovers.count_factors_of_split
#check factors_eq_of_finiteAbelian

-- Proposition 6.1.1 · p. 119. Tensoring on either side preserves projectives and induces commuting
-- Grothendieck-ring actions on the projective Grothendieck group. The left action and the action
-- of the opposite ring commute on the projective Grothendieck group. The projective class formulas
-- identify each action with tensor product.
#check projective_tensor_left
#check projective_tensor_right
#check SimpleProjectiveCovers.leftTensor_class
#check SimpleProjectiveCovers.rightTensor_class
#check SimpleProjectiveCovers.leftRepresentation_of
#check SimpleProjectiveCovers.rightRepresentation_of
#check SimpleProjectiveCovers.projectiveBimodule

-- Proposition 6.1.2 · p. 119. The summand multiplicities of Pₖ in Pᵢ ⊗ Z and Z ⊗ Pᵢ are [Xₖ ⊗ Z* :
-- Xᵢ] and [*Z ⊗ Xₖ : Xᵢ], respectively. Both formulas are biproduct isomorphisms. The split Hom
-- hypothesis follows from algebraic closure, and finiteness of the simple classes from finite
-- abelianness.
#check SimpleProjectiveCovers.decomposition
#check SimpleProjectiveCovers.tensorRightDecomposition
#check SimpleProjectiveCovers.tensorLeftDecomposition

-- Proposition 6.1.3 · p. 120. Duals of projectives are projective, and every projective
-- object is injective. The proofs use the triangle identity and a split exact sequence.
#check projective_dual
#check injective_of_projective

-- Remark 6.1.4 · p. 120. When all projectives are injective, any object
-- of finite projective dimension is projective. In finite length, either
-- every object is semisimple and projective or some object has infinite dimension.
#check projective_of_finite_projective_dimension
#check projectiveDimension_top_of_not_projective
#check semisimple_or_infinite_projective_dimension

-- Remark 6.1.5 · p. 120. By 6.1.3 an indecomposable projective is injective. Its
-- unique simple subobject is its socle.
#check HasFiniteLength.simple_socle_of_injective
#check simple_socle_of_projective
#check existsUnique_simple_subobject_of_projective

-- Definition 6.1.6 · p. 120. In the basis of projective covers the regular object's
-- coefficient at i is FPdim(Xᵢ), even when the cover has several composition factors.
#check FiniteTensorCategory.fpDim
#check SimpleProjectiveCovers.regularObject

-- Definition 6.1.7 · p. 120. Sum FPdim(Xᵢ) FPdim(Pᵢ) over simple classes.
#check FiniteTensorCategory.globalFPDim
#check finiteTensorGlobalFPDim
#check SimpleProjectiveCovers.categoryFPDim_eq

-- Remark 6.1.8 · p. 120. In a fusion category the covers can be the identity maps.
-- The formula reduces to the sum of squared simple FP dimensions.
#check finiteTensorGlobalFPDim_eq_fusionGlobalFPDim

-- Example 6.1.9 · p. 120. For a finite-dimensional quasi-Hopf algebra H the regular
-- object represents the forgetful functor. Hence FPdim(Rep(H)) = dimₖ(H).
#check QuasiFiberStructure.globalFPDim_eq_finrank_end
#check QuasiAntipode.globalFPDim_eq_finrank
#check FiniteVectorSpaces.fusionGlobalFPDim_eq_one

-- Exercise 6.1.10 · p. 120. For a finite group G acting on a finite tensor category C,
-- both C ⋊ G and Cᴳ have FP dimension |G| FPdim(C). The check covers Cᴳ in the fusion
-- case with |G| nonzero in k.
#check EquivariantObject.globalFPDim

-- Proposition 6.1.11 · p. 120. Both actions of z ∈ Gr(C) on the regular object R act by FPdim(z);
-- the image of R in Gr(C) ⊗ ℂ is a regular element. Both projective actions have the FP
-- eigenvalue. The Cartan map intertwines the actions and sends the regular object to a nonzero
-- regular vector in the simple basis.
#check SimpleProjectiveCovers.fpDim_eq_dimensionCharacter
#check SimpleProjectiveCovers.regularObject_action
#check SimpleProjectiveCovers.cartanMap_action
#check SimpleProjectiveCovers.regularImage_pairing
#check SimpleProjectiveCovers.regularImage_isRegularElement

-- Remark 6.1.12 · p. 121. If P covers the unit and N counts simple classes, then
-- N · FPdim(P) ≤ FPdim(C). The estimate applies to any projective cover of the unit.
#check SimpleProjectiveCovers.unitCover_fpDim_le
#check FiniteTensorCategory.card_mul_unitCover_fpDim_le

-- Definition 6.1.13 · p. 121. Integrality asks that every simple FP dimension be integral.
#check SimpleProjectiveCovers.IsIntegral

-- Proposition 6.1.14 · p. 121. Integrality is equivalent to a tensor equivalence with
-- Rep(H) for a finite-dimensional quasi-Hopf algebra. Take the projective P of (6.1)
-- and use Hom(P,−) as in (6.4). In place of the extension via 1.11.2, lift bases along
-- the tensor products of covers and extend invertibility from simple pairs by exactness.
#check SimpleProjectiveCovers.integralFiber_finrank
#check SimpleProjectiveCovers.integralFiberBase
#check SimpleProjectiveCovers.liftTensorBasis_coverBasis
#check integralTensorIso
#check SimpleProjectiveCovers.integralQuasiFiber
#check SimpleProjectiveCovers.integralQuasiFiber_apply
#check SimpleProjectiveCovers.isIntegral_iff_exists_quasiFiber
#check SimpleProjectiveCovers.isIntegral_of_representation
#check SimpleProjectiveCovers.isIntegral_iff_quasiHopf

-- Corollary 6.1.15 · p. 121. H ↦ Rep(H) bijects finite-dimensional quasi-Hopf algebras
-- modulo twists and isomorphisms with integral finite tensor categories modulo tensor
-- equivalence. By 5.13.7 the chosen quasi-fiber functor does not enter the relation.
#check IntegralTensorCategory.equivalent_iff
#check IntegralTensorCategory.forgetFiber
#check IntegralTensorCategory.classification
#check IntegralTensorCategory.classification_mk
#check IntegralTensorCategory.classification_symm_mk

-- Theorem 6.1.16 · p. 121. A surjective quasi-tensor functor preserves projectives. The weighted
-- Hom bound on simples propagates to subquotients of all images. Equality forces each projective
-- cover to have projective image. Neither semisimplicity nor tensor coherence is assumed.
#check QuasiTensorStructure.regularWeight_tensor
#check QuasiTensorStructure.exists_regularWeight_scalar
#check QuasiTensorStructure.projective_image_cover
#check QuasiTensorStructure.preservesProjectives_of_dominant

-- Exercise 6.1.17 · p. 122. A quasi-Hopf subalgebra is a unital subalgebra closed under
-- coproduct and antipode with the associator and inverse in its tensor cube. Prove that
-- semisimplicity descends to such subalgebras in arbitrary characteristic.

/-! ### §6.2. Categorical freeness -/

-- Theorem 6.2.1 · p. 122. A surjective quasi-tensor functor carries R_C to (FPdim(C)/FPdim(D)) R_D
-- in the complexified projective group. The equality holds coefficient by coefficient on
-- projective covers. The stronger weight formula pairs the image with every target object. All
-- coefficients are real, so the same equality holds after complexification.
#check QuasiTensorStructure.preservesProjectives_of_dominant
#check QuasiTensorStructure.regularWeight_eq
#check QuasiTensorStructure.regularObjectImage

-- Corollary 6.2.2 · p. 123. The ratio FPdim(C)/FPdim(D) is at least one and is an algebraic
-- integer. It equals ∑ᵢ FPdim(Xᵢ) dim Hom(F(Pᵢ),𝟙_D). The coefficient at the tensor unit is a sum
-- of algebraic integers, with a contribution of at least one from the source unit cover.
#check QuasiTensorStructure.dimensionRatio_eq_sum
#check QuasiTensorStructure.one_le_dimensionRatio
#check QuasiTensorStructure.dimensionRatio_isIntegral

-- Remark 6.2.3 · p. 123. For fusion categories this specializes 3.3.13(3) to the fusion rings.

-- Lemma 6.2.4 · p. 123. For a surjective quasi-tensor functor F : C → D with right adjoint I,
-- FPdim(I(Y)) = FPdim(C) FPdim(Y) / FPdim(D). A linear adjunction turns the regular weight into
-- the dimension of the right adjoint. No exactness assumption on the right adjoint is needed.
#check QuasiTensorStructure.regularWeight_eq
#check QuasiTensorStructure.rightAdjointDimension

-- Corollary 6.2.5 · p. 123. A surjective quasi-tensor image of an integral finite tensor category
-- is integral. F(R_C) is a direct sum of copies of R_D with integer multiplicity
-- FPdim(C)/FPdim(D). For integral sources the ratio is a positive natural number. The isomorphism
-- of actual biproducts follows by comparing the multiplicities of the indecomposable projective
-- covers.
#check QuasiTensorStructure.dimensionRatio_nat
#check QuasiTensorStructure.integral_of_dominant
#check SimpleProjectiveCovers.integralRegularObject
#check QuasiTensorStructure.map_integralRegularObject

-- Corollary 6.2.6 · p. 124. A finite-dimensional quasi-Hopf algebra H is free over
-- a quasi-Hopf subalgebra B. Restrict the regular representation and apply 6.2.5.
-- The positive rank and the B-linear isomorphism with Bⁿ are both explicit conclusions.
#check QuasiBialgebra.Embedding
#check FiniteModuleRep.restrict_dominant
#check QuasiBialgebra.Embedding.restrict_isTensorFunctor
#check QuasiFiberStructure.exists_regular_vector
#check FiniteModuleRep.free_of_regular_iso
#check QuasiBialgebra.Embedding.exists_free_basis
#check QuasiBialgebra.Embedding.free
#check QuasiBialgebra.Embedding.finrank_dvd
#check free_of_injective_bialgHom
#check finrank_dvd_of_injective_bialgHom_of_field

-- Corollary 6.2.7 · p. 124. The grouplikes form a group and its group algebra embeds
-- as a Hopf subalgebra. Use Mathlib's linear independence directly. Apply 6.2.6 and
-- Lagrange to get both divisibilities, extending the numerical result to arbitrary fields.
#check linearIndep_groupLikeVal
#check IsGroupLikeElem.mul
#check IsGroupLikeElem.antipode_mul_cancel
#check liftGroupLikeBialgHom_injective
#check finite_groupLike
#check groupLikeSubgroupMap_injective
#check groupLikeSubgroupMap_antipode
#check card_groupLike_dvd_finrank
#check card_groupLike_subgroup_dvd_finrank
#check orderOf_groupLike_dvd_finrank
#check orderOf_dvd_finrank_of_isGroupLikeElem

/-! ### §6.3. Injective and surjective tensor functors -/

-- Proposition 6.3.1 · p. 124. An injective tensor functor from a finite tensor category to a
-- locally finite tensor category sends simples to simples. The source is finite. Local finiteness
-- suffices for the target, with no semisimplicity assumption on either side.
#check IsTensorFunctor.simple_obj_of_full

-- Remark 6.3.2 · p. 124. Restriction from 2 × 2 matrices to upper triangular matrices
-- is exact and fully faithful on these modules, but the natural two-dimensional simple
-- acquires an invariant line. This example concerns abelian categories.

-- Proposition 6.3.3 · p. 125. For an injective tensor functor C → D, FPdim(C) ≤ FPdim(D), with
-- equality exactly for equivalences. Compare projective covers of corresponding simples. Equality
-- forces every target simple to occur and every cover comparison to be invertible. Proposition
-- 6.3.1 supplies preservation of simples.
#check QuasiTensorStructure.image_cover_epi
#check QuasiTensorStructure.dimension_bound_of_simple
#check QuasiTensorStructure.injectiveDimension_of_simple
#check IsTensorFunctor.injectiveDimension

-- Proposition 6.3.4 · p. 125. For a surjective tensor functor C → D, FPdim(C) ≥ FPdim(D), with
-- equality exactly for equivalences. In the corrected argument use Gr(D) and K₀(D)
-- for the target regular object. The comparison holds even for dominant quasi-tensor functors.
-- At equality the right adjoint preserves FP dimensions, and both adjunction maps are
-- isomorphisms.
#check FiniteTensorCategory.isIso_of_mono_of_fpDim_eq
#check QuasiTensorStructure.surjectiveDimension
#check IsTensorFunctor.surjectiveDimension

-- Corollary 6.3.5 · p. 126. For the actual subquotient image, equality with the
-- source dimension characterizes injectivity, and equality with the target dimension
-- characterizes surjectivity. A quotient of maximal length in the image supplies
-- projective presentations, so the canonical factorization is between finite tensor categories.
#check subquotientImage.finiteAbelian
#check subquotientImage.isTensorSubcategory
#check subquotientImage.finiteTensorCategory
#check subquotientImage.factorization
#check subquotientImage.dominant_corestrict
#check subquotientImage.isTensorFunctor_corestrict
#check subquotientImage.isTensorFunctor_inclusion
#check IsTensorFunctor.canonicalFactors_isEquivalence
#check IsTensorFunctor.canonicalImageDimension
#check IsTensorFunctor.subquotientImageDimension

-- Corollary 6.3.6 · p. 126. A tensor functor factoring through a category of dimension below both
-- end categories can be neither injective nor surjective. The factorization may be given up to
-- natural isomorphism. Fullness would force the first factor to be full, and dominance would force
-- the second to be dominant. Either contradicts the dimension bound.
#check IsDominant.of_comp_iso
#check IsTensorFunctor.not_full_not_dominant

/-! ### §6.4. The distinguished invertible object -/

-- Take D(i) to be the simple quotient of the dual of Pᵢ and put ρ = D(0), where 0 labels the unit.

-- Lemma 6.4.1 · p. 126. The distinguished simple Xρ is invertible. The projective Hom
-- calculation shows that Xρ ⊗ Xρ* has the class of the unit. In Mathlib, EGNO's X* is Xᘁ.
#check exists_distinguishedObject
#check IsDistinguishedObject.nonempty_iso
#check IsDistinguishedObject.finrank_hom
#check IsDistinguishedObject.finrank_hom_dual
#check IsDistinguishedObject.isTensorInvertible

-- Lemma 6.4.2 · p. 126. The dual Pᵢ* is isomorphic to P_{*i} ⊗ Xρ and has head *Xᵢ ⊗ Xρ.
-- Here P_{*i} is the chosen projective cover of the opposite dual *Xᵢ.
#check IsDistinguishedObject.dual_cover
#check IsDistinguishedObject.dual_projective_iso
#check IsDistinguishedObject.dual_simple_iso

-- Corollary 6.4.3 · p. 126. Iterating 6.4.2 gives Xᵢ** ≅ Xρ* ⊗ **Xᵢ ⊗ Xρ and
-- the corresponding isomorphisms for projective covers, with either choice of cover.
#check IsProjectiveCover.doubleDual_cover_iso
#check IsDistinguishedObject.doubleDual_projective_iso
#check IsDistinguishedObject.doubleDual_covers_iso
#check IsDistinguishedObject.doubleDual_simple_iso

-- Definition 6.4.4 · p. 127. The distinguished object is the simple covered by
-- the dual of a projective cover of the tensor unit.
#check IsDistinguishedObject

-- Corollary 6.4.5 · p. 127. The dual regular projective has the same multiplicities as
-- the regular projective. This gives H ≅ H* as left H-modules, with (aφ)(b) = φ(ba).
#check QuasiFiberStructure.finrank_of_invertible
#check QuasiFiberStructure.finrank_dual
#check SimpleProjectiveCovers.integralRegularObject_selfDual
#check QuasiBialgebra.IsQuasiHopf.exists_frobeniusEquiv
#check QuasiBialgebra.IsQuasiHopf.frobenius

-- Remark 6.4.6 · p. 127. Theorem 7.18.7 characterizes the same object using Hopf bimodules.

/-! ### §6.5. Integrals in quasi-Hopf algebras and unimodular categories -/

-- Definition 6.5.1 · p. 127. Left and right integrals for an augmented algebra are
-- subspaces characterized by the multiplication rule on the indicated side.
#check leftIntegrals
#check rightIntegrals

-- Remark 6.5.2 · p. 127. The basis sum in a finite group algebra is a two-sided integral.
#check groupAlgebra_sum_mem_integrals

-- Proposition 6.5.3 · p. 127. Under the Frobenius isomorphism the left integrals are
-- precisely the preimages of multiples of ε. The antipode gives the right integral line.
#check frobenius_mem_leftIntegrals
#check frobenius_apply_leftIntegral
#check finrank_leftIntegrals_of_frobenius
#check QuasiAntipode.integralEquiv
#check QuasiBialgebra.IsQuasiHopf.finrank_leftIntegrals
#check QuasiBialgebra.IsQuasiHopf.finrank_rightIntegrals

-- Example 6.5.4 · p. 127. The left integral (∑ₐ gᵃ)xⁿ⁻¹ and the right integral
-- xⁿ⁻¹(∑ₐ gᵃ), 0 ≤ a < n, are nonzero by the normal form basis from 5.5.6.
-- Left multiplication by g acts on them by 1 and qⁿ⁻¹ respectively, so they are nonproportional.
#check TaftGenerators.leftIntegral_mem
#check TaftGenerators.rightIntegral_mem
#check TaftGenerators.g_mul_rightIntegral
#check TaftGenerators.integrals

-- Right multiplication preserves the left integral space; its one-dimensional action is α.
#check mul_mem_leftIntegrals

-- Proposition 6.5.5 · p. 128. The action I x = α(x) I on the left integral line
-- defines a character. Its representation is the simple head of the distinguished cover.
#check integralCharacter
#check mul_eq_integralCharacter_smul
#check QuasiBialgebra.IsQuasiHopf.distinguishedCharacter
#check QuasiBialgebra.IsQuasiHopf.mul_eq_distinguishedCharacter_smul
#check FiniteModuleRep.cover_integralCharacter
#check QuasiAntipode.isDistinguishedObject_ofCharacter
#check QuasiAntipode.iso_of_isDistinguishedObject

-- Proposition 6.5.6 · p. 128. For a nonzero left integral I in a finite-dimensional
-- quasi-Hopf algebra, semisimplicity, ε(I) ≠ 0, I² ≠ 0 and rescaling to an idempotent
-- by a nonzero scalar are equivalent. The proof works over an arbitrary field.
#check integral_sq_ne_zero_iff
#check normalized_integral_idempotent
#check exists_normalized_leftIntegral_of_isSemisimpleRing
#check QuasiBialgebra.IsQuasiHopf.semisimple_rep_of_counit_ne_zero
#check QuasiBialgebra.IsQuasiHopf.semisimple_iff_rep
#check QuasiBialgebra.IsQuasiHopf.semisimple_iff_counit_ne_zero
#check QuasiBialgebra.IsQuasiHopf.semisimple_tfae

-- Definition 6.5.7 · p. 128. For Rep(H), the distinguished class is the unit exactly
-- when α = ε, equivalently when the left and right integral spaces coincide.
#check IsUnimodularCategory
#check HasCoincidentIntegrals
#check QuasiBialgebra.IsQuasiHopf.hasCoincidentIntegrals_iff_character
#check QuasiAntipode.isUnimodularCategory_iff

-- Remark 6.5.8 · p. 128. The name recalls the equality of left and right Haar measures.

-- Remark 6.5.9 · p. 128. A semisimple finite tensor category is unimodular.
-- For semisimple H we obtain α = ε and equality of both integral lines.
#check FusionCategory.isUnimodular
#check QuasiBialgebra.IsQuasiHopf.distinguishedCharacter_eq_counit
#check QuasiBialgebra.IsQuasiHopf.hasCoincidentIntegrals

-- Exercise 6.5.10 · p. 128. Compute the projective covers and distinguished objects of the
-- Nichols and Taft examples. In (i) the corrected criterion for Nichols is that n be even.
-- In (ii) the right Taft integral from 6.5.4 is outside the left integral line.
-- In (iii) show that small quantum sl₂ at odd order is unimodular while its dual is not.
-- Compute the distinguished grouplike and compare with the associated graded Hopf algebra.
#check TaftGenerators.rightIntegral_not_mem

/-! ### §6.6. Degeneracy of the Cartan matrix -/

-- In the trace composite use coev_P followed by φ_P on the P factor, then ev_{P*}.
-- This is the corrected order on p. 129.
-- Theorem 6.6.1 · p. 129. A natural isomorphism between the identity and the double dual forces
-- the Cartan determinant of a nonsemisimple finite tensor category to vanish in the ground field.
-- The simple traces give a nonzero kernel vector. The split-field proof only requires the natural
-- transformation to be invertible at the unit and imposes no tensor compatibility.
#check leftQuantumTrace_projective_eq_zero
#check leftQuantumTrace_factors
#check leftQuantumTrace_sum_factors
#check SimpleProjectiveCovers.cartan_mulVec_leftQuantumTrace
#check SimpleProjectiveCovers.cartan_det_eq_zero
#check FiniteTensorCategory.cartanDegenerate

/-! ### §6.7. Bibliographical notes -/

-- The chapter traces categorical freeness to the finite tensor category analogue of
-- Nichols–Zoeller freeness and relates Cartan degeneracy to the result of Lorenz.
-- In the finite-dimensional Hopf case the distinguished character is the distinguished
-- grouplike of the dual Hopf algebra. The construction of the character is in 6.5.5.

end Chapter06

end books.Etingof_Tensor_Categories
