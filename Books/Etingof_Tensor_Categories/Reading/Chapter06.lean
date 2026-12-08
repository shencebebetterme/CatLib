module

public import CatLib.CategoryTheory.Abelian.QuasiFrobeniusDimension
public import CatLib.HopfAlgebra.GroupAlgebraIntegral
public import Books.Etingof_Tensor_Categories.Reading.FiniteTensorStatements
public import CatLib.Models.FiniteVectorSpaces.Dimension

namespace Books.Etingof_Tensor_Categories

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

-- Proposition 6.1.1 · p. 119. Tensoring on the left or right by any object preserves
-- projectives. Statement only for the induced commuting actions of Gr(C) on K₀(C).
#check projective_tensor_left
#check projective_tensor_right

-- Proposition 6.1.2 · p. 119. In projective coordinates the coefficient at k for Pᵢ ⊗ Z is
-- [Xₖ ⊗ Z* : Xᵢ]. For Z ⊗ Pᵢ it is [*Z ⊗ Xₖ : Xᵢ]. The Lean equalities compute these
-- Hom dimensions. The direct-sum isomorphisms in the book are statement only.
#check SimpleProjectiveCovers.tensorRight_coefficient
#check SimpleProjectiveCovers.tensorLeft_coefficient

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

-- Remark 6.1.5 · p. 120. Statement only. An indecomposable projective has simple socle.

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

-- Example 6.1.9 · p. 120. For finite-dimensional quasi-Hopf H, FPdim(Rep(H)) equals the dimension
-- of H over k. The case H = k is the category of finite-dimensional spaces, with one simple class
-- and global FP dimension one. Statement only for general H.
#check FiniteVectorSpaces.fusionGlobalFPDim_eq_one

-- Proposition 6.1.11 · p. 120. Statement only. Both actions of z ∈ Gr(C) on the
-- regular object R act by FPdim(z); the image of R in Gr(C) ⊗ ℂ is a regular element.

-- Remark 6.1.12 · p. 121. Statement only. If P covers the unit and N counts simple
-- classes, then N · FPdim(P) ≤ FPdim(C).

-- Definition 6.1.13 · p. 121. Integrality asks that every simple FP dimension be integral.
#check SimpleProjectiveCovers.IsIntegral

-- Proposition 6.1.14 · p. 121. Statement only. A finite tensor category is integral
-- exactly when it is tensor equivalent to Rep(H) for some finite-dimensional quasi-Hopf H.

-- Corollary 6.1.15 · p. 121. Statement only. H ↦ Rep(H) bijects quasi-Hopf algebras
-- of finite dimension modulo twists and isomorphism with integral finite tensor
-- categories modulo tensor equivalence.

-- Theorem 6.1.16 · p. 121. Statement only. A surjective quasi-tensor functor preserves projectives.
#check FiniteTensorStatements.preservesProjectives

/-! ### §6.2. Categorical freeness -/

-- Theorem 6.2.1 · p. 122. Statement only. A surjective quasi-tensor functor carries
-- R_C to (FPdim(C)/FPdim(D)) R_D in the complexified projective group.
#check FiniteTensorStatements.regularObjectImage

-- Corollary 6.2.2 · p. 123. Statement only. The ratio FPdim(C)/FPdim(D) is at least
-- one and is an algebraic integer. It equals ∑ᵢ FPdim(Xᵢ) dim Hom(F(Pᵢ),𝟙_D).

-- Remark 6.2.3 · p. 123. For fusion categories this specializes 3.3.13(3) to the fusion rings.

-- Lemma 6.2.4 · p. 123. Statement only. The right adjoint scales object dimensions
-- by the same ratio.
#check FiniteTensorStatements.rightAdjointDimension

-- Corollary 6.2.5 · p. 123. Statement only. A surjective quasi-tensor image of an
-- integral finite tensor category is integral; F(R_C) is a direct sum of copies of R_D
-- with integer multiplicity FPdim(C)/FPdim(D).

-- Corollary 6.2.6 · p. 124. Statement only. A finite-dimensional quasi-Hopf algebra
-- H is free over a quasi-Hopf subalgebra B, so dim B divides dim H.

-- Corollary 6.2.7 · p. 124. Mathlib proves linear independence of the grouplikes
-- of H. Statement only for the subgroup-algebra inclusion and the consequences
-- |G(H)| ∣ dim H and ord(g) ∣ dim H.
#check linearIndep_groupLikeVal

/-! ### §6.3. Injective and surjective tensor functors -/

-- Proposition 6.3.1 · p. 124. Statement only. An injective tensor functor from a finite
-- tensor category to a locally finite tensor category sends simples to simples.
#check FiniteTensorStatements.preservesSimples

-- Remark 6.3.2 · p. 124. Restriction from 2 × 2 matrices to upper triangular matrices
-- is exact and fully faithful on these modules, but the natural two-dimensional simple
-- acquires an invariant line. This example concerns abelian categories.

-- Proposition 6.3.3 · p. 125. Statement only. Injectivity gives the dimension inequality
-- from source to target; equality characterizes equivalences.
#check FiniteTensorStatements.injectiveDimension

-- Proposition 6.3.4 · p. 125. Statement only. Surjectivity reverses that inequality,
-- again with equality precisely for equivalences.
#check FiniteTensorStatements.surjectiveDimension

-- Corollary 6.3.5 · p. 126. Statement only. The dimension of the subquotient image equals
-- the source dimension precisely for injective F and the target dimension precisely for surjective F.
#check subquotientImage

-- Corollary 6.3.6 · p. 126. Statement only. A tensor functor factoring through a
-- category of dimension below both end categories can be neither injective nor surjective.

/-! ### §6.4. The distinguished invertible object -/

-- Take D(i) to be the simple quotient of the dual of Pᵢ and put ρ = D(0), where 0 labels the unit.

-- Lemma 6.4.1 · p. 126. Statement only. The simple object Xρ has a two-sided tensor inverse.
#check IsTensorInvertible

-- Lemma 6.4.2 · p. 126. Statement only. Tensoring the right dual of Pᵢ with Xρ on
-- the right gives P_D(i); the same formula holds for the simple quotients.

-- Corollary 6.4.3 · p. 126. Statement only. For each simple and each projective cover,
-- the double left dual is isomorphic to Xρ* ⊗ (double right dual) ⊗ Xρ.

-- Definition 6.4.4 · p. 127. The distinguished object is the simple covered by
-- the dual of a projective cover of the tensor unit.
#check IsDistinguishedObject

-- Corollary 6.4.5 · p. 127. Statement only. Every finite-dimensional quasi-Hopf
-- algebra H is isomorphic to its linear dual as a left H-module (the Frobenius property).

-- Remark 6.4.6 · p. 127. Theorem 7.18.7 characterizes the same object using Hopf bimodules.

/-! ### §6.5. Integrals in quasi-Hopf algebras and unimodular categories -/

-- Definition 6.5.1 · p. 127. Left and right integrals for an augmented algebra are
-- subspaces characterized by the multiplication rule on the indicated side.
#check leftIntegrals
#check rightIntegrals

-- Remark 6.5.2 · p. 127. The basis sum in a finite group algebra is a two-sided integral.
#check groupAlgebra_sum_mem_integrals

-- Proposition 6.5.3 · p. 127. Statement only. For a finite-dimensional quasi-Hopf algebra
-- the spaces of left and right integrals each have dimension one.

-- Example 6.5.4 · p. 127. Statement only. In the Taft algebra with generators g,x and
-- parameter n, (∑ₐ gᵃ)xⁿ⁻¹ and xⁿ⁻¹(∑ₐ gᵃ), 0 ≤ a < n, span different integral lines.
-- Right multiplication preserves the left integral space; its one-dimensional action is α.
#check mul_mem_leftIntegrals

-- Proposition 6.5.5 · p. 128. Statement only. For Rep(H) the distinguished simple is
-- the one-dimensional representation given by the distinguished character α.

-- Proposition 6.5.6 · p. 128. For a nonzero left integral I, ε(I) ≠ 0 iff I² ≠ 0,
-- and then I/ε(I) is idempotent. Statement only for equivalence with semisimplicity of H.
#check integral_sq_ne_zero_iff
#check normalized_integral_idempotent

-- Definition 6.5.7 · p. 128. The distinguished class is the unit; on a quasi-Hopf
-- algebra the corresponding condition is equality of the two integral subspaces.
#check IsUnimodularCategory
#check HasCoincidentIntegrals

-- Remark 6.5.8 · p. 128. The name recalls the equality of left and right Haar measures.

-- Remark 6.5.9 · p. 128. A semisimple finite tensor category is unimodular.
-- Statement only for the quasi-Hopf consequence that α = ε and the integral lines agree.
#check FusionCategory.isUnimodular

/-! ### §6.6. Degeneracy of the Cartan matrix -/

-- Theorem 6.6.1 · p. 129. Statement only. In a nonsemisimple finite tensor category,
-- a natural isomorphism Id ≅ ** forces the Cartan determinant to vanish in k.
#check FiniteTensorStatements.cartanDegenerate

/-! ### §6.7. Bibliographical notes -/

-- The chapter traces categorical freeness to the finite tensor category analogue of
-- Nichols–Zoeller freeness and relates Cartan degeneracy to the result of Lorenz.

end Chapter06

end Books.Etingof_Tensor_Categories
