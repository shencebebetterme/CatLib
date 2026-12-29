/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 19:14:56 +08:00
-/
module

public import CatLib.HopfAlgebra.TensorAntipode
public import CatLib.HopfAlgebra.FiniteModuleRep.Opposite
public import CatLib.HopfAlgebra.Opposite
public import CatLib.TensorCategory.Reconstruction.HopfClassification
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import CatLib.TensorCategory.CoendReconstruction.HopfClassification
public import CatLib.HopfAlgebra.Primitive.Symmetric
public import CatLib.HopfAlgebra.Primitive.Operations
public import CatLib.HopfAlgebra.Taft.Integrals
public import CatLib.HopfAlgebra.Coopposite
public import CatLib.HopfAlgebra.AntipodeInvolutive
public import CatLib.HopfAlgebra.PrimeDimensionLemmas
public import CatLib.HopfAlgebra.Quantum.TwistHopfAlgebra
public import CatLib.HopfAlgebra.QuantumDouble.IntegralDual
public import CatLib.HopfAlgebra.FiniteDualCoalgebra
public import CatLib.HopfAlgebra.AssociatedGraded.Bosonization
import Mathlib.RingTheory.HopfAlgebra.Primitive
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import CatLib.HopfAlgebra.Primitive.Enveloping
public import CatLib.HopfAlgebra.Quantum.SL2.Uniqueness
public import CatLib.HopfAlgebra.Quantum.DrinfeldJimbo
public import CatLib.HopfAlgebra.Functions.Classification
public import CatLib.HopfAlgebra.EnvelopingInjection
public import CatLib.HopfAlgebra.SymmetricCocycle
public import CatLib.HopfAlgebra.Cartier.SmashProduct
public import CatLib.HopfAlgebra.Cartier.MilnorMoore
public import CatLib.HopfAlgebra.Functions.Monoid
public import CatLib.HopfAlgebra.Reduced.Basic
public import CatLib.HopfAlgebra.Generation.Pointed
public import CatLib.TensorCategory.Reconstruction.Quasi.Bialgebra
public import CatLib.TensorCategory.Reconstruction.Quasi.UniquenessNormalized
public import CatLib.TensorCategory.Reconstruction.Quasi.Classification
public import CatLib.TensorCategory.Reconstruction.Quasi.HopfClassification
public import CatLib.HopfAlgebra.QuasiRep.FiniteAntipode
public import CatLib.HopfAlgebra.QuasiRep.FPDim
public import CatLib.HopfAlgebra.FiniteModuleRep.TwistClassification

public import CatLib.HopfAlgebra.Quantum.TwistedDoubleAntipode

public import CatLib.HopfAlgebra.FiniteBialgebraPrimitives
public import CatLib.HopfAlgebra.AntipodeComultiplication
public import CatLib.HopfAlgebra.Quantum.FiberGauge
public import CatLib.Models.GradedVec.Twist
public import CatLib.HopfAlgebra.Quantum.QuantumGroup
public import CatLib.HopfAlgebra.Quantum.HighestWeight.GenericEquivalence
public import CatLib.HopfAlgebra.Quantum.HighestWeight.SignTwist
public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.RepresentationTheory.Rep.Basic

namespace books.Etingof_Tensor_Categories

open CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ## Chapter 5. Representation categories of Hopf algebras -/
section Chapter05
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ### §5.1. Fiber functors -/

-- Definition 5.1.1 · p. 91. A quasi-fiber functor is exact, faithful and k-linear with finite-dimensional
-- values, with natural tensor and unit comparisons. A fiber functor satisfies the strong monoidal
-- coherence laws.
#check QuasiFiberStructure
#check IsFiberFunctor

-- Example 5.1.2 · p. 91. The forgetful functors on graded vector spaces and finite group representations
-- are fiber functors. This is the underlying forgetful functor on representations.
#check forget₂ (Rep ℚ (Multiplicative ℤ)) (ModuleCat ℚ)

-- Example 5.1.3 · p. 91. A cohomologically nontrivial grading associator obstructs a fiber functor;
-- forgetting grading still gives a quasi-fiber functor.

-- Example 5.1.4 · p. 91. Evaluation of a finite-dimensional local system at a basepoint of a connected
-- space gives a fiber functor.

/-! ### §5.2. Bialgebras -/

-- Theorem 5.2.1 · p. 92. The algebra End(F) is a finite-dimensional bialgebra. Use 1.8.15
-- to transport the tensorator conjugation to Δ. Testing on three fibers reduces coassociativity
-- to the monoidal functor axiom and naturality at the associator. The two unit laws say that
-- evaluation at the tensor unit is the counit. Both maps are unital algebra homomorphisms.
#check externalEndAlgEquiv
#check FiberEnd.comul
#check FiberEnd.comul_app
#check FiberEnd.comul_apply
#check FiberEnd.counit
#check FiberEnd.app_unit
#check FiberEnd.tensor_ext
#check FiberEnd.triple_naturality
#check FiberEnd.coassoc
#check FiberEnd.rTensor_counit_comul
#check FiberEnd.lTensor_counit_comul
#check FiberEnd.bialgebra
#check FiberEnd.ofFiberFunctor
#check FiberEnd.finite_of_fiberFunctor

-- Definition 5.2.2 · p. 92. A bialgebra combines a unital associative algebra and a counital coalgebra
-- with compatible multiplication and comultiplication. A morphism preserves both structures.
#check Bialgebra
#check BialgHom

-- Theorem 5.2.3 · p. 92. A bialgebra acts on a tensor product through Δ and on k through ε.
-- For finite-dimensional H this gives a finite ring category and a fiber functor. A pair (C,F)
-- is equivalent over vector spaces to the representations of End(F), by two finite free covers
-- and the tensorator of F. In the opposite direction the action recovers H as a bialgebra.
-- The two maps descend to inverse bijections on classes, with monoidal identification of fibers.
#check FiniteModuleRep.tensor_ρ_apply_tmul
#check FiniteModuleRep.unit_ρ_apply
#check FiniteModuleRep.finiteAbelian
#check FiniteModuleRep.ringCategory
#check FiniteModuleRep.isFiberFunctor
#check FiberEquivalent
#check FiberEnd.comparison_isEquivalence
#check FiberEnd.comparisonMonoidal
#check FiberEnd.reconstruction
#check FiniteModuleRep.endBialgEquiv
#check FiniteModuleRep.endBialgEquiv_apply
#check FiberEnd.pullbackBialgEquiv
#check FiniteModuleRep.restrict_fiberEquivalent
#check FiberEnd.fiberEquivalent_iff
#check FiberPair.representations_endBialgebra
#check FiniteBialgebra.endBialgebra_representations
#check FiberPair.classification

-- Remark 5.2.4 · p. 93. Rep gives an equivalence of groupoids. On one side the arrows are
-- bialgebra isomorphisms. On the other they are isomorphism classes of equivalences over Vec.
-- The bijection on isomorphism classes above is the object-level assertion.

-- Exercise 5.2.5 · p. 93. Dualize a finite-dimensional bialgebra by transposing the product,
-- coproduct, unit and counit. These declarations treat the case with an antipode.
#check QuantumDouble.dualBialgebra
#check QuantumDouble.dual_comul
#check QuantumDouble.dualComul_apply

-- Exercise 5.2.6 · p. 93. For finite M, identify the endomorphisms of the forgetful functor on
-- M-graded spaces with Fun(M,k), and its dual with k[M]. The checks give Δf(x,y) = f(xy)
-- and ε(f) = f(1). In k[M] every basis vector is grouplike, even for infinite M.
#check FiniteFunctions.comul_apply
#check FiniteFunctions.counit_apply

-- Exercise 5.2.7 · p. 93. Reconstruct a bialgebra from a biexact monoidal structure on all
-- H-modules with monoidal forgetful functor, without finiteness assumptions. The subsequent
-- comodule tensor product sends coefficients a,b to ab in that order.
#check FiniteRightComodule.coefficientSpace_tensor

/-! ### §5.3. Hopf algebras -/

-- Proposition 5.3.1 · p. 94. Transpose the endomorphism at X* using the image under F of the
-- dual pairing. EGNO calls X* the left dual, written Xᘁ in Mathlib. The two contractions
-- of the coproduct reduce by naturality at evaluation and coevaluation to ε times the identity.
-- This constructs the antipode from one-sided duality and proves both convolution laws.
#check FiberEnd.antipode
#check FiberEnd.antipode_app
#check FiberEnd.antipode_evaluation
#check FiberEnd.antipode_coevaluation
#check FiberEnd.coevaluation_mul_antipode
#check FiberEnd.mul_antipode_evaluation
#check FiberEnd.coevaluation_comul
#check FiberEnd.comul_evaluation
#check FiberEnd.mul_antipode_lTensor_comul
#check FiberEnd.mul_antipode_rTensor_comul
#check FiberEnd.hopfOfFiberFunctor

-- Definition 5.3.2 · p. 94. An antipode on a bialgebra is a linear map satisfying the two convolution
-- inverse laws. Mathlib's HopfAlgebra packages this data.
#check HopfAlgebra

-- Exercise 5.3.3 · p. 94. On a finite-dimensional Hopf dual, transpose the antipode.
#check QuantumDouble.dualAntipode_apply
#check QuantumDouble.dualAntipode_laws
#check QuantumDouble.dualHopfAlgebra

-- Exercise 5.3.4 · p. 94. The finite dual of any bialgebra is a bialgebra.
-- These checks give the underlying coalgebra and its evaluation formula.
#check FiniteDual.coalgebra
#check FiniteDual.comul_eval

-- Proposition 5.3.5 · p. 95. A convolution inverse of the identity coincides with the antipode; uniqueness
-- already follows from one side when an antipode exists.
#check HopfAlgebra.eq_antipode_of_convMul_id_eq_one

-- Proposition 5.3.6 · p. 95. The antipode reverses both the multiplication
-- and the comultiplication. It preserves the unit and the counit.
#check HopfAlgebra.antipode_mul_antidistrib
#check comul_antipode_reverse
#check HopfAlgebra.antipode_one
#check HopfAlgebra.counit_antipode

-- Corollary 5.3.7 · p. 95. On the ordinary dual vector space the transpose of ρ(S(a))
-- gives EGNO's left dual (Mathlib's right dual). For bijective S, use S⁻¹ for the opposite
-- dual and transport the first pairing along the bidual isomorphism. Only the representations
-- must be finite-dimensional. The evaluation and coevaluation are the ordinary ones in Vec.
#check FiniteModuleRep.dual_ρ_apply
#check FiniteModuleRep.dualEvaluation_apply
#check FiniteModuleRep.dualCoevaluation_apply
#check FiniteModuleRep.exactPairing
#check FiniteModuleRep.rightRigidCategory
#check FiniteModuleRep.inverseDual_ρ_apply
#check FiniteModuleRep.bidualIso
#check FiniteModuleRep.inverseExactPairing
#check FiniteModuleRep.inverseEvaluation_apply
#check FiniteModuleRep.inverseCoevaluation_apply
#check FiniteModuleRep.rigidCategory
#check FiniteModuleRep.isTensorCategory
#check FiniteModuleRep.finiteTensorCategory

-- Remark 5.3.8 · p. 96. Transpose the coefficient matrix and apply S or S⁻¹.
-- The two resulting comodule pairings use the ordinary contractions in vector spaces.
#check RightCoaction.dualOf_eval
#check FiniteRightComodule.dualEvaluation_apply
#check FiniteRightComodule.dualCoevaluation_apply
#check FiniteRightComodule.inverseDual_coefficient
#check FiniteRightComodule.inverseEvaluation_apply
#check FiniteRightComodule.inverseCoevaluation_apply

-- Remark 5.3.9 · p. 96. The antipode reverses the coproduct, reflecting reversal of factors by rigid
-- duality.
#check rightDualTensorIso

-- Definition 5.3.10 · p. 96. EGNO requires bijectivity of the antipode in addition to the usual two
-- convolution identities.
#check HasBijectiveAntipode

-- Remark 5.3.11 · p. 96. Mathlib follows the convention that a Hopf algebra has an antipode without a
-- separate bijectivity axiom.
#check HopfAlgebra

-- Theorem 5.3.12 · p. 96. Restrict the bijection of 5.2.3 using the antipode of 5.3.1
-- and rigidity from 5.3.7. Every bialgebra isomorphism between Hopf algebras respects S.
-- The two maps on classes use the chosen fiber functor and the representation category.
-- Bijectivity in the book's convention follows from 5.3.15.
#check antipode_bialgEquiv
#check TensorFiberPair.tensorCategory
#check TensorFiberPair.antipode_bijective
#check TensorFiberPair.endHopfAlgebra
#check FiniteHopfAlgebra.antipode_bijective
#check FiniteHopfAlgebra.representations
#check TensorFiberPair.classification

-- Exercise 5.3.13 · p. 96. For functions on a finite monoid and the algebra of
-- any monoid, an antipode exists exactly when every element is invertible.
-- In both cases inversion gives an involutive antipode. The affine group scheme
-- observation is separate from these two monoid statements.
#check FiniteFunctions.admitsAntipode_iff
#check FiniteFunctions.antipode_apply
#check FiniteFunctions.functions_antipode_involutive
#check FiniteFunctions.monoidAlgebra_admitsAntipode_iff
#check FiniteFunctions.monoidAlgebra_antipode_of
#check FiniteFunctions.monoidAlgebra_antipode_involutive

-- Exercise 5.3.14 · p. 96. The grouplikes form a group with inversion induced by S.
#check GroupLike.toUnits
#check GroupLike.val_inv

-- Proposition 5.3.15 · pp. 96–97. In finite dimension an antipode is bijective.
-- Project onto a stabilized image of an even power of S. This algebra map agrees with
-- the identity on that image. The two contractions of the triple coproduct give uniqueness
-- of the convolution inverse, so agreement descends one power at a time to all of H.
#check algHom_ext_of_antipode
#check algHom_ext_of_antipode_pow
#check rangeProjection
#check antipodeEvenPower
#check finite_antipode_bijective

-- Remark 5.3.16 · p. 97. Invertibility in 5.3.15 also follows categorically from the equivalence given by
-- dualization in 4.2.10.

-- Exercise 5.3.17 · p. 97. Reverse the product, the coproduct or both. Use S⁻¹ for a
-- single reversal and S for both. Identify H with the double reversal and Hᵒᵖ with Hᶜᵒᵖ,
-- then show that Rep(Hᵐᵒᵖ) is tensor equivalent to Rep(H) with tensor order reversed.
-- For (i), restrict along the antipode isomorphism from the co-opposite to the
-- opposite. The flip of tensor factors intertwines the co-opposite action with
-- the reversed product of Definition 2.1.5. The arrows keep their direction.
-- For (ii), a commutative or cocommutative bialgebra with antipode satisfies S² = id.
#check MulOpposite.hopfAlgebraOpCop
#check MulOpposite.antipode_opCop
#check MulOpposite.antipode_opCop_bijective
#check MulOpposite.antipodeEquivOpCop
#check MulOpposite.cooppositeEquivOp
#check CatLib.antipode_bialgEquiv
#check FiniteModuleRep.coopposite_flip_comm
#check FiniteModuleRep.cooppositeTensorIso
#check FiniteModuleRep.cooppositeEquivalence
#check FiniteModuleRep.oppositeEquivalence
#check FiniteModuleRep.oppositeEquivalence_linear
#check FiniteModuleRep.oppositeEquivalence_isMonoidal
#check FiniteModuleRep.oppositeEquivalence_action
#check FiniteModuleRep.oppositeEquivalence_tensorator
#check PrimeDimension.antipode_sq_of_commute
#check antipode_sq_of_cocomm

-- Definition 5.3.18 · p. 97. Reversing multiplication, respectively comultiplication, gives the opposite,
-- respectively co-opposite, bialgebra. For Hopf algebras each uses the inverse antipode.
-- The opposite uses Mathlib's coalgebra on Hᵐᵒᵖ. Its convolution identities
-- follow by interchanging the two equations for the co-opposite.
#check MulOpposite.bialgebra
#check MulOpposite.counit_op
#check MulOpposite.comul_op
#check MulOpposite.hopfAlgebra
#check MulOpposite.antipode_op
#check MulOpposite.antipode_bijective
#check Coopposite.bialgebra
#check Coopposite.comul_equiv
#check Coopposite.hopfAlgebra
#check Coopposite.antipode_of

-- Exercise 5.3.19 · p. 97. Tensor products preserve bialgebras and bialgebras with antipode.
-- The antipode is S_A ⊗ S_B, so it is bijective when both factors are.
#check TensorProduct.instBialgebra
#check TensorProduct.antipode_def
#check HasBijectiveAntipode.tensorProduct

/-! ### §5.4. Reconstruction theory in the infinite setting -/

-- Theorem 5.4.1 · p. 98. Extend 1.10.1 to tensor products by multiplying coefficients
-- on the tensor fiber. To recover H, evaluate the coefficients of finite right comodules.
-- Cyclic submodules give injectivity and finite quotients of the dual give surjectivity.
-- The three bijections on classes distinguish arbitrary bialgebras, bialgebras with
-- an antipode (EGNO left duals) and those with an invertible antipode (both duals).
#check MatrixCoefficient.coeff_mul_coeff
#check MatrixCoefficient.bialgebra
#check FiniteRightComodule.tensor_coact
#check FiniteRightComodule.isFiberFunctor
#check FiniteRightComodule.ringCategory
#check MatrixCoefficient.comparison_monoidal
#check MatrixCoefficient.fiberEquivalent
#check FiniteRightComodule.recoverCoeff_injective
#check FiniteRightComodule.recoverCoeff_surjective
#check FiniteRightComodule.coendBialgEquiv
#check MatrixCoefficient.pushBialgEquiv
#check FiniteRightComodule.corestrict_fiberEquivalent
#check MatrixCoefficient.fiberEquivalent_iff
#check RingFiberPair.classification
#check MatrixCoefficient.antipode_coeff_pair
#check MatrixCoefficient.hopfAlgebra
#check FiniteRightComodule.rightRigidCategory
#check LeftDualFiberPair.classification
#check MatrixCoefficient.hasBijectiveAntipode
#check FiniteRightComodule.rigidCategory
#check FiniteRightComodule.isTensorCategory
#check RigidFiberPair.classification

-- Remark 5.4.2 · p. 98. Uniqueness of left duals gives another proof of uniqueness of the reconstructed
-- antipode.
#check rightDualIso

-- Remark 5.4.3 · p. 98. Proposition 5.3.15 can fail in infinite dimension. A nonbijective
-- antipode can give a finite-dimensional comodule category with left duals but no right duals.

-- Example 5.4.4 · p. 98. The coend of algebraic representations recovers regular functions on the affine
-- group. For representations of a discrete group it gives its proalgebraic completion. In characteristic
-- zero semisimple, triangular and unipotent representations give the proreductive, prosolvable and
-- prounipotent completions; finite quotients give the profinite completion.
-- In (vi) the canonical homomorphism has dense image for the inverse limit of the Zariski
-- topologies on the algebraic groups. It need not be injective. In (vii) the characteristic-zero
-- Lie algebra versions use all, semisimple, triangular and unipotent representations respectively.

/-! ### §5.5. More examples of Hopf algebras -/

-- Example 5.5.1 · p. 99. The primitive coproduct on Lie generators extends to the enveloping
-- algebra. The counit kills generators and the antipode negates them.
#check UniversalEnvelopingAlgebra
#check UniversalEnvelopingAlgebra.instHopfAlgebra
#check UniversalEnvelopingAlgebra.comul_ι
#check UniversalEnvelopingAlgebra.counit_ι
#check UniversalEnvelopingAlgebra.antipode_ι

-- Definition 5.5.2 · p. 99. The primitives are the (1,1)-skew-primitives in the bialgebra.
#check Bialgebra.IsPrimitiveElem

-- Exercise 5.5.3 · p. 100. Primitives are closed under Lie brackets. Their counit is zero
-- and their antipode is negation.
#check Bialgebra.IsPrimitiveElem.commutator
#check Bialgebra.counit_eq_zero_of_comul_eq_tmul_add_tmul
#check Bialgebra.IsPrimitiveElem.antipode_eq_neg

-- Proposition 5.5.4 · p. 100. The primitives of S(V) are V and those of U(g) are g.
-- Evaluate P(x + y) = P(x) + P(y) at y = x. A primitive doubles, while the leading term
-- in degree n is multiplied by 2^n. In U(g), permuting letters changes only lower degrees.
-- The ordered-word representation proves injectivity on g by acting on the empty word.
#check Primitive.commutator_mem_words
#check Primitive.insert_leading
#check Primitive.lower_degree
#check Primitive.isPrimitiveElem_iff_mem
#check SymmetricAlgebra.isPrimitiveElem_iff
#check SymmetricAlgebra.primitiveEquiv
#check UniversalEnvelopingAlgebra.ι_injective
#check UniversalEnvelopingAlgebra.primitive_eq_range
#check UniversalEnvelopingAlgebra.primitiveEquiv
#check UniversalEnvelopingAlgebra.primitiveEquiv_lie

-- Remark 5.5.5 · p. 100. In characteristic p the pth power of a primitive in the symmetric algebra is
-- again primitive.
#check Bialgebra.IsPrimitiveElem.pow_char

-- Example 5.5.6 · p. 100. For a primitive nth root q, the Taft algebra has dimension n², with gⁿ=1, xⁿ=0
-- and gx=q xg. Its coproduct makes g grouplike and x (1,g)-skew-primitive.
-- At n = 2 this is Sweedler’s algebra. The checks give the augmented presentation and a
-- basis from the stated dimension. Constructing the Hopf structure is part of Exercise 5.5.9.
#check TaftGenerators
#check TaftGenerators.span_monomial
#check TaftGenerators.linearIndependent_monomial
-- Under the stated coproduct the antipode has square q on x. The algebra is neither
-- commutative nor cocommutative, and x is outside the span of 1−g.
#check TaftGenerators.not_commute
#check TaftGenerators.nontrivial_skewPrimitive
#check TaftGenerators.antipode_sq_x
#check TaftGenerators.antipode_sq_ne_one
#check TaftGenerators.not_cocomm

-- Exercise 5.5.7 · p. 100. For a (g,h)-skew-primitive x, ε(x) = 0 and S(x) = −g⁻¹xh⁻¹.
-- Multiplication on the left by a and on the right by b translates (g,h) to (agb,ahb).
#check Coalgebra.counit_eq_zero_of_comul_eq_tmul_add_tmul
#check Coalgebra.IsSkewPrimitiveElem.antipode_eq
#check Coalgebra.IsSkewPrimitiveElem.translate

-- Example 5.5.8 · p. 100. The Nichols example of dimension 2ⁿ⁺¹ adjoins an involution to the exterior
-- algebra on n generators, acting by sign. Each generator is skew-primitive relative to the involution.

-- Exercise 5.5.9 · p. 101. Verify the Hopf structures on U(𝔤), Taft and Nichols algebras
-- from Examples 5.5.1, 5.5.6 and 5.5.8.

-- Exercise 5.5.10 · p. 101. Give H ⋊ k[G] the unique Hopf structure extending both factors
-- when G acts by Hopf automorphisms. Identify its representations with Rep(H)ᴳ.

/-! ### §5.6. The quantum group Uq (sl2 ) -/

-- Definition 5.6.1 · p. 101. For q≠±1 the quotient presentation has raising and lowering generators and an
-- invertible Cartan generator; F12 opens the five relations.
#check QuantumSL2
#check QuantumSL2Generator.Relation

-- Theorem 5.6.2 · p. 101. The prescribed Hopf operations on Uq(sl₂) are unique.
-- Squaring S gives conjugation by K, hence S is bijective even in infinite dimension.
#check QuantumSL2.delta_relations
#check QuantumSL2.anti_relations
#check QuantumSL2.hopfAlgebra
#check QuantumSL2.comul_gen
#check QuantumSL2.counit_gen
#check QuantumSL2.antipode_gen
#check QuantumSL2.antipode_sq
#check QuantumSL2.hasBijectiveAntipode
#check QuantumSL2.unique
#check QuantumSL2.isGroupLike_K
#check QuantumSL2.isSkewPrimitive_E
#check QuantumSL2.isSkewPrimitive_F

-- Exercise 5.6.3 · p. 101. Verify the formulas of 5.6.2 on all the defining relations
-- and check the two antipode identities on the generators.
#check QuantumSL2.delta_relations
#check QuantumSL2.anti_relations
#check QuantumSL2.hopfAlgebra

-- Definition 5.6.4 · p. 101. The symmetric quantum integer [n]q is the quotient of qⁿ−q⁻ⁿ by q−q⁻¹.
-- Negating n negates the value.
#check quantumInteger
#check quantumInteger_neg
-- The product of [1]q through [n]q is the symmetric quantum factorial.
#check QuantumGroup.quantumFactorial
#check QuantumGroup.quantumFactorial_succ

-- Remark 5.6.5 · p. 102. Writing K=qʰ heuristically gives h as the limit of (K−K⁻¹)/(q−q⁻¹) at q=1.

-- Integral forms and quantum Frobenius · pp. 101–103. The De Concini–Kac form uses E, F, K±¹,
-- Lusztig’s form uses divided powers Eⁿ/[n]ᵥ! and Fⁿ/[n]ᵥ! before specialization. Both are Hopf
-- forms. For odd order ℓ ≥ 3 the small quotient imposes Eˡ = Fˡ = 0 and Kˡ = 1 and has dimension ℓ³.
-- The corrected maps are Uᴰᴷ_q ↠ u_q ↪ Uᴸ,ᴵ_q, where Uᴸ,ᴵ_q = Uᴸ_q/(Kˡ−1). Their composite is the
-- specialization of the integral inclusion followed by this last quotient. Killing E, F, K−1 in
-- Uᴸ,ᴵ_q gives U(sl₂) in characteristic zero and the divided-power hyperalgebra in positive
-- characteristic. For prime ℓ the text also describes reduction to the restricted enveloping
-- algebra and reduction of quantum Frobenius to Frobenius. These specializations remain open here.

/-! ### §5.7. The quantum group Uq (g) -/

-- Definition 5.7.1 · p. 103. For a symmetrizable Cartan matrix, Uq(g) has Chevalley generators Eᵢ,Fᵢ,Kᵢ±¹.
-- The toral conjugation and commutator laws are supplemented by the positive and negative quantum Serre
-- relations (5.12–5.15). The commutator uses Kᵢ−Kᵢ⁻¹. The Serre coefficients are specialized
-- Gaussian binomials, defined even at a zero of a quantum factorial.
-- Whenever [1−aᵢⱼ]! is invertible they give precisely the printed divided-power relations.
#check QuantumGroup.Datum
#check QuantumGroup.Datum.ofFinite
#check QuantumGroup.U
#check QuantumGroup.relations
#check QuantumGroup.commutator
#check QuantumGroup.quantumChoose
#check QuantumGroup.quantumChoose_mul_factorials
#check QuantumGroup.lift
#check QuantumGroup.nodeMap
#check QuantumGroup.serre_expansion
#check QuantumGroup.serre_eq_zero_iff_divided
#check QuantumGroup.dividedSerre_E
#check QuantumGroup.dividedSerre_F

-- Theorem 5.7.2 · p. 103. The formulas of 5.6.2 at each node extend uniquely to a Hopf
-- structure on Uq(g). The two Serre polynomials are skew primitive in the tensor
-- calculation. Their antipode images vanish in the quotient. The Chevalley involution
-- conjugates the antipode to its inverse. Uniqueness only needs the values on Eᵢ,Fᵢ,Kᵢ.
#check QuantumGroup.serre_coproduct
#check QuantumGroup.serre_coproduct_flip
#check QuantumGroup.serre_antipode
#check QuantumGroup.serre_antipode_left
#check QuantumGroup.delta_relations
#check QuantumGroup.epsilon_relations
#check QuantumGroup.anti_relations
#check QuantumGroup.hopfAlgebra
#check QuantumGroup.comul_gen
#check QuantumGroup.counit_gen
#check QuantumGroup.antipode_gen
#check QuantumGroup.hasBijectiveAntipode
#check QuantumGroup.unique

-- Remark 5.7.3 · p. 103. At q=1 the quantum Chevalley–Serre relations recover the classical
-- enveloping-algebra relations in the indicated limit.

-- Remark 5.7.4 · p. 103. At roots of unity, restricted forms and small quantum groups have higher-rank
-- analogues.

/-! ### §5.8. Representations of quantum groups and quantum function algebras -/

-- Highest weights · p. 104. For generic q, the sl₂ Verma module has basis Fʲv and is simple
-- for integral λ < 0. For λ ≥ 0 its simple quotient Vλ has dimension λ+1. Equation (5.16)
-- decomposes Vᵢ ⊗ Vⱼ into Vᵢ₊ⱼ₋₂ₜ for 0 ≤ t ≤ min(i,j). In higher rank, Eᵢv = 0 and
-- Kᵢv = qᵢ^⟨λ,αᵢ∨⟩v with qᵢ = qᵈⁱ. For dominant λ the relations Fᵢ^(⟨λ,αᵢ∨⟩+1)v = 0
-- yield the simple quotient. Its Weyl character gives the classical tensor product rules.
-- For a finite-type datum, assume k algebraically closed of characteristic different from
-- two and q of infinite order. The same list of dominant weights decomposes the tensor
-- product of type-I simples and the product of their Weyl characters. Each multiplicity
-- is the dimension of the space of intertwiners from the corresponding simple.
#check QuantumGroup.FiniteTypeOne.simpleClassEquiv
#check QuantumGroup.exists_tensorRep_highestSimple_equiv
#check QuantumGroup.FiniteTypeOne.characterRingEquiv
#check QuantumGroup.FiniteTypeOne.tensor_multiplicity
#check QuantumGroup.FiniteTypeOne.finrank_hom_tensor
-- At generic q the divided-power category restricts equivalently to the
-- ordinary one. In characteristic zero the comparison is strong monoidal.
#check QuantumGroup.Lusztig.WeightModule.restrict_isEquivalence
#check QuantumGroup.Lusztig.WeightModule.tensor_decomposition
#check QuantumGroup.Lusztig.WeightModule.characterRingEquiv

-- Remark 5.8.1 · p. 104. For generic q, finite-dimensional irreducibles of Uq(sl₂) are highest-weight
-- type-I modules tensored by a sign character. In rank r and characteristic different
-- from two there are 2ʳ choices of signs.
#check QuantumGroup.exists_equiv_tensor_oneDim

-- Exercise 5.8.2 · p. 104. Establish the Verma basis and the PBW basis FⁱKʲEʳ with
-- i,r ≥ 0 and j ∈ ℤ. Determine the center and its action on each Vλ for generic q.

-- Small quantum sl₂ · pp. 104–105. At odd order ℓ, V₀,…,Vₗ₋₁ descend to the small quantum
-- group. In its Grothendieck ring apply (5.16) with Vₘ replaced by 2Vₘ₋ₗ + V₂ₗ₋ₘ₋₂ only
-- for ℓ ≤ m ≤ 2ℓ−2. Thus V₁Vₗ₋₁ = 2V₀ + 2Vₗ₋₂. This is a class identity in a
-- nonsemisimple category. The two copies of the unit obstruct the weak based-ring axiom.

-- Exercise 5.8.3 · p. 105. Prove that V₀,…,Vₗ₋₁ exhaust the small quantum group simples.
-- Compute the tensor products and compare with the restricted theory in characteristic ℓ.

-- Exercise 5.8.4 · p. 105. For odd order ℓ ≥ 3 prove centrality of Eˡ, Fˡ, Kˡ in Uq(sl₂).
-- Describe the simple modules and the Grothendieck ring. Compare with modular sl₂.

-- Definition 5.8.5 · p. 105. The quantum function algebra is the coend of the fiber functor on type-I
-- representations, equivalently the span of their matrix coefficients in the finite dual.
-- The underlying sum is ⨁λ Vλ ⊗ Vλ*. At q = 1 one recovers the regular functions on G.
-- The check here is the ambient finite dual. It does not construct the type-I subspace.
#check finiteDual

-- Exercise 5.8.6 · p. 105. Express the Hopf operations on Oq(G) in matrix-coefficient bases.

-- Remark 5.8.7 · p. 106. Dualizing quantum Frobenius gives a map of coordinate Hopf algebras. Reduction at
-- a prime order root yields the usual Frobenius map on functions.

/-! ### §5.9. Absence of primitive elements -/

-- Corollary 5.9.1 · p. 106. Every primitive in a finite-dimensional bialgebra
-- over a characteristic-zero field vanishes.
#check finiteBialgebra_primitive_eq_zero

-- Remark 5.9.2 · p. 106. Exponentiating a hypothetical nonzero primitive after extension to formal Laurent
-- series would produce infinitely many grouplikes in finite dimension. Distinct grouplikes are linearly
-- independent.
#check linearIndep_groupLikeVal

-- Corollary 5.9.3 · p. 106. A finite-dimensional commutative Hopf algebra over
-- an algebraically closed field of characteristic zero is the function algebra
-- of a finite group, unique up to isomorphism. Its characters form that group.
#check FiniteFunctions.tangent_eq_zero
#check FiniteFunctions.character_separates
#check FiniteFunctions.card_characters
#check FiniteFunctions.classification
#check FiniteFunctions.classification_antipode
#check FiniteFunctions.recover
#check FiniteFunctions.unique

/-! ### §5.10. The Cartier-Gabriel-Kostant theorem -/

-- Proposition 5.10.1 · p. 106. Over a characteristic-zero field U(Prim H) embeds
-- in H. Use the word filtration for the injectivity criterion of 1.13.8, then 5.5.4.
#check UniversalEnvelopingAlgebra.lift_injective_of_isPrimitiveElem
#check Bialgebra.primitiveLieSubalgebra
#check Bialgebra.primitiveEnvelopingMap
#check Bialgebra.primitiveEnvelopingMap_ι
#check Bialgebra.primitiveEnvelopingMap_range
#check Bialgebra.primitiveEnvelopingMap_injective

-- Theorem 5.10.2 · pp. 106–107. For H cocommutative over an algebraically closed
-- field of characteristic zero, the grouplikes act on Prim H by conjugation.
-- The regular comodule splits into translates of the identity block U(Prim H).
-- In the book’s filtration proof both coalgebras are pointed, so a coalgebra map
-- preserves their coradical filtrations. The final associated graded comparison uses S(𝔤).
-- Use doubling on the word filtration for the induction after (5.17). In Mathlib's
-- skew monoid algebra the normal form is a finite sum of x[g], sent to xg in H.
#check weightSpace_isInternal
#check Cartier.mem_weightSpace_iff
#check Primitive.mem_primitiveAlgebra_of_reducedComul
#check Cartier.identityBlock
#check Cartier.primitiveAction
#check Cartier.envelopingAction
#check Cartier.action_mul
#check Cartier.smashMap_injective
#check Cartier.smashMap_surjective
#check Cartier.smashEquiv
#check Cartier.smashEquiv_single
#check Cartier.counit_single
#check Cartier.comul_single
#check Cartier.smashEquiv_antipode

-- Lemma 5.10.3 · p. 107. A symmetric tensor u in S(V)⊗S(V) satisfying (5.18)
-- over a characteristic-zero field equals Δw−w⊗1−1⊗w. Doubling on homogeneous
-- polynomials has eigenvalue 2^d, and the cocycle equation rules out degree one.
#check SymmetricAlgebra.Cocycle.IsCocycle.doubling
#check SymmetricAlgebra.Cocycle.double_sub_two
#check SymmetricAlgebra.Cocycle.mem_iSup_eigenspace_ne_two
#check SymmetricAlgebra.exists_coboundary_of_symmetric_cocycle

-- Remark 5.10.4 · p. 108. With only the trivial grouplike, the preceding
-- classification identifies H with U(Prim H) via the canonical map.
-- The positive-characteristic counterexample (5.19) takes p an odd prime. Add
-- ∑_{0<i<p} (binom(p,i)/p) xⁱ ⊗ xᵖ⁻ⁱ to the primitive formula for Δ(y) in k[x,y],
-- using integer coefficients before reduction. The resulting y is outside the subalgebra
-- generated by the primitives. The checks cover the characteristic-zero assertion.
#check Cartier.milnorMoore
#check Cartier.milnorMoore_ι

-- Corollary 5.10.5 · p. 108. Every commutative Hopf algebra in characteristic
-- zero is reduced. For the local step use an invariant derivation on the
-- augmentation filtration. Translate to arbitrary field-valued points, and
-- pass from finite-type subbialgebras to the given algebra.
#check HopfReduction.derivation_nilpotent
#check HopfReduction.euler_order
#check HopfReduction.vanishes_near_one
#check HopfReduction.exists_finiteType_subbialgebra
#check HopfReduction.exists_annihilator_at_point
#check commutativeHopfAlgebra_isReduced

-- Remark 5.10.6 · p. 108. Reducedness specializes in finite dimension to the étale function-algebra
-- description over an algebraically closed field in Corollary 5.9.3.

/-! ### §5.11. Pointed tensor categories and Hopf algebras -/

-- Definition 5.11.1 · p. 108. A tensor category is pointed exactly when every simple object has a
-- two-sided tensor inverse.
#check IsPointedTensorCategory

-- Example 5.11.2 · p. 108. Vec_G^ω is pointed. Each simple is a line in degree g and its
-- inverse is the line in degree g⁻¹. The book also discusses finite p-groups in characteristic p.
#check TwistedGradedVec.pointed

-- Definition 5.11.3 · p. 108. A Hopf algebra is pointed when its underlying coalgebra is pointed,
-- equivalently when its category of finite comodules is pointed.
#check IsPointedCoalgebra

-- Exercise 5.11.4 · p. 108. Prove pointedness for cocommutative Hopf algebras over
-- the book’s algebraically closed field, for Taft and Nichols algebras, and for Uq(𝔤).

-- Remark 5.11.5 · p. 109. For a pointed Hopf algebra the coradical filtration is multiplicative and
-- antipode stable, giving an associated graded Hopf algebra.
#check Coradical.filteredAlgebra
#check Coradical.filteredAntipode
#check IsPointedCoalgebra.associatedGraded
#check IsPointedCoalgebra.associatedGraded_pointed

-- Example 5.11.6 · p. 109. Taft algebras and the exterior-algebra examples are coradically
-- graded. For q of infinite multiplicative order, the Eᵢ commute with all Fⱼ in the associated
-- graded of Uq(g).

-- Conjecture 5.11.7 · p. 109. Conjecture in the supplied edition. Every finite-dimensional pointed Hopf
-- algebra in characteristic zero is generated by grouplikes and skew-primitives.
#check pointedHopfGenerationConjecture

-- Definition 5.11.8 · p. 109. Tensor generation means that every object is a subquotient of a finite sum
-- of tensor words in the generators.
#check TensorGeneratedBy

-- Proposition 5.11.9 · pp. 109–110. A pointed Hopf algebra is generated by
-- grouplikes and skew-primitives iff objects of composition length two tensor-generate
-- its finite right comodules. Their coefficients span the first coradical stage.
-- The reconstruction in 5.4.1 identifies the product of coefficients with a tensor coefficient.
#check FiniteRightComodule.subquotients_biproduct_iff_coefficients
#check FiniteRightComodule.coefficientSpace_tensor
#check FiniteRightComodule.coefficients_words
#check FiniteRightComodule.tensorGeneratedBy_iff_adjoin
#check FiniteRightComodule.iSup_length_two_coefficients_eq_coradical
#check FiniteRightComodule.iSup_length_two_coefficients_eq_firstSpan
#check FiniteRightComodule.pointed_generation_iff

-- Conjecture 5.11.10 · p. 110. Conjecture in the supplied edition. A finite pointed tensor category in
-- characteristic zero is tensor-generated by objects of length two.
#check pointedTensorGenerationConjecture

/-! ### §5.12. Quasi-bialgebras -/

-- Definition 5.12.1 · p. 110. A quasi-fiber structure is normalized when both unit comparison diagrams
-- commute, so its tensor comparison acts by the identity on a unit factor under the canonical
-- identifications.
#check QuasiFiberStructure.IsNormalized

-- Definition 5.12.2 · p. 110. Two quasi-fiber structures J₁ and J₂ on the same functor differ by the
-- twist J₁⁻¹J₂.
#check QuasiFiberStructure.twist
#check QuasiFiberStructure.twist_comp

-- Exercise 5.12.3 · p. 110. Transport along the two unit comparisons normalizes any
-- quasi-fiber functor, preserving its underlying exact linear functor.
#check QuasiFiberStructure.normalized
#check QuasiFiberStructure.normalized_isNormalized
#check QuasiFiberStructure.exists_normalized

-- Proposition 5.12.4 · p. 111. Diagram (5.20) defines Φ on three fibers. Comparing the two
-- iterates of Δ gives (5.21), and the pentagon gives (5.22). Normalization and the triangle
-- give (5.23) and (5.24). No monoidal coherence of the quasi-fiber functor is assumed.
#check FiberEnd.quasiComul
#check FiberEnd.quasiCounit
#check FiberEnd.quasiAssociator
#check FiberEnd.quasiAssociator_diagram
#check FiberEnd.quasi_coassoc
#check FiberEnd.quasiAssociatorIso_pentagon
#check FiberEnd.quasiAssociator_pentagon
#check FiberEnd.quasiCounit_left
#check FiberEnd.quasiCounit_right
#check FiberEnd.quasiAssociator_normalized
#check FiberEnd.quasiBialgebra
#check FiberEnd.quasiEnd_finiteDimensional

-- Definition 5.12.5 · p. 111. A quasi-bialgebra is a unital algebra with algebra maps Δ and ε and an
-- invertible associator Φ satisfying the four identities of 5.12.4.
#check QuasiBialgebra
#check QuasiBialgebra.ofBialgebra

-- Definition 5.12.6 · p. 111. A twist T is an invertible tensor normalized on both legs.
-- Changing comparisons sends Δ to T⁻¹Δ(−)T and Φ to the five-factor product of §5.12.
#check QuasiBialgebra.Twist
#check QuasiBialgebra.Twist.twistedDelta
#check QuasiBialgebra.Twist.twistedAssociator
#check QuasiBialgebra.Twist.trivial_twistedAssociator
#check FiberEnd.quasiComul_twist
#check FiberEnd.quasiAssociator_twist
#check FiberEnd.exists_normalizedTwist

-- Theorem 5.12.7 · p. 112. Taking End(F) and taking finite representations with the
-- forgetful functor give inverse bijections on classes. The pair includes the underlying
-- functor up to natural isomorphism. Its tensor comparison can vary by a twist.
#check QuasiFiberEquivalent
#check QuasiBialgebra.GaugeEquiv
#check QuasiBialgebra.monoidalCategory
#check QuasiBialgebra.ringCategory
#check QuasiBialgebra.quasiFiberStructure_isNormalized
#check FiberEnd.quasiReconstruction_of_quasiFiber
#check FiberEnd.pullbackGaugeEquiv
#check QuasiBialgebra.GaugeEquiv.quasiFiberEquivalent
#check QuasiBialgebra.recover
#check QuasiFiberPair.ofQuasiFiber
#check QuasiFiberPair.classification
#check QuasiFiberPair.classification_mk
#check QuasiFiberPair.classification_symm_mk

-- Proposition 5.12.8 · p. 112. With EGNO left duals (Mathlib RightRigidCategory), the
-- dimensions of the fibers are FP dimensions. Exact functors with these simple dimensions
-- are isomorphic. Transporting the tensor maps gives the twist, normalized if both pairs are.
#check QuasiFiberStructure.finrank_eq_fpDim
#check QuasiFiberStructure.nonempty_iso
#check QuasiFiberStructure.twist_comp
#check QuasiFiberStructure.unique_up_to_twist
#check QuasiFiberStructure.unique_up_to_normalized_twist

-- Exercise 5.12.9 · p. 112. Extend 5.2.7 to normalized quasi-tensor constraints, obtaining
-- a quasi-bialgebra and a monoidal equivalence on all modules.

-- Remark 5.12.10 · p. 112. Uniqueness can fail for an infinite category: fiber functors on complex
-- Rep(SL₂) may send the standard representation to any integer dimension at least two.

/-! ### §5.13. Quasi-bialgebras with an antipode and quasi-Hopf algebras -/

-- Proposition 5.13.1 · p. 113. Choose ξ by 5.12.8. Its pairing gives S by transposition,
-- and comparison with the transported evaluation and coevaluation gives α and β. The two
-- triangles give the contractions of Φ and Φ⁻¹ in (5.28), using only EGNO left duals.
#check FiberEnd.quasiDualStructure
#check FiberEnd.quasiDualIso
#check FiberEnd.quasiAntipode
#check FiberEnd.quasiAlpha
#check FiberEnd.quasiBeta
#check FiberEnd.quasi_eval_identity
#check FiberEnd.quasi_coeval_identity
#check FiberEnd.quasiEvaluation_coevaluation
#check FiberEnd.quasiCoevaluation_evaluation
#check FiberEnd.quasi_triangle
#check FiberEnd.quasi_triangle_inv
#check FiberEnd.quasiAntipodeOfIso
#check FiberEnd.reconstructedQuasiAntipode

-- Definition 5.13.2 · p. 113. A quasi-antipode satisfies (5.27) and (5.28). It gives
-- EGNO left duals in Rep(H). Bijectivity gives duals on both sides.
#check QuasiAntipode
#check QuasiBialgebra.IsQuasiHopf
#check QuasiAntipode.dualEvaluation
#check QuasiAntipode.dualCoevaluation
#check QuasiAntipode.rightRigidCategory
#check QuasiAntipode.rigidCategory
#check QuasiAntipode.isTensorCategory

-- Remark 5.13.3 · p. 113. For finite-dimensional H, every quasi-antipode is bijective.
-- By 4.2.10 the action on duals detects the action on all modules, including the regular one.
#check QuasiAntipode.bijective
#check QuasiAntipode.isQuasiHopf

-- Exercise 5.13.4 · p. 113. For a unit u, replace (S,α,β) by (uSu⁻¹,uα,βu⁻¹).
-- Show that every other quasi-antipode arises this way for exactly one u.

-- Remark 5.13.5 · p. 114. Changing the chosen duality identification conjugates the quasi-antipode data.

-- Example 5.13.6 · p. 114. A normalized 3-cocycle on a finite group twists the associator of its function
-- algebra diagonally in the point-mass basis, realizing the twisted graded category.
-- With S acting by inversion, the corrected quasi-antipode has α(g) = ω(g,g⁻¹,g)⁻¹
-- and β(g) = 1. This check is the categorical associator on homogeneous tensors.
#check GradedVec.twistAssociator_homogeneous

-- Twisting the quasi-antipode · p. 114. For J = ∑ aᵢ ⊗ bᵢ and J⁻¹ = ∑ cᵢ ⊗ dᵢ, retain S
-- and take αᴶ = ∑ S(aᵢ)αbᵢ, βᴶ = ∑ cᵢβS(dᵢ).

-- Theorem 5.13.7 · p. 114. Finite tensor categories admitting a quasi-fiber functor
-- correspond to finite-dimensional quasi-Hopf algebras up to isomorphism and twist.
-- On the category side equivalence forgets the functor, by 5.12.8. On the algebra side
-- it forgets the choice of quasi-antipode.
#check FiberEnd.quasiAntipode_bijective
#check FiberEnd.isQuasiHopf
#check QuasiFiberTensorCategory.ofQuasiFiber
#check QuasiFiberTensorCategory.equivalent_iff
#check FiniteQuasiHopfAlgebra.representations
#check QuasiFiberTensorCategory.classification
#check QuasiFiberTensorCategory.classification_mk
#check QuasiFiberTensorCategory.classification_symm_mk

-- Exercise 5.13.8 · p. 114. The vector-space dimension is FP dimension on Rep(H).
#check QuasiAntipode.fpDim_eq_finrank
#check QuasiAntipode.fpDim_eq_finrank_of_finiteDimensional

-- Remark 5.13.9 · p. 114. Dual coquasi-bialgebra and coquasi-Hopf reconstruction extends the formalism to
-- categories of possibly infinite rank.

/-! ### §5.14. Twists for bialgebras and Hopf algebras -/

-- Definition 5.14.1 · p. 114. A normalized invertible J in H⊗H is a bialgebra twist exactly when
-- (id⊗Δ)(J)(1⊗J)=(Δ⊗id)(J)(J⊗1).
#check IsBialgebraTwist

-- Exercise 5.14.2 · p. 115. With Q = m(S ⊗ id)J the twisted antipode is Q⁻¹ S(−) Q.
-- Its conjugating unit has inverse m(id ⊗ S)J⁻¹, even in infinite dimension.
#check TwistedBy.antipodeUnit
#check TwistedBy.antipodeMap
#check TwistedBy.left_antipode_identity
#check TwistedBy.right_antipode_identity
#check TwistedBy.hopfAlgebra
#check TwistedBy.antipode_bijective

-- Remark 5.14.3 · p. 115. Twisting preserves the tensor category of modules. The twisted antipode is
-- conjugated by the invertible element obtained by contracting J against S.

-- Proposition 5.14.4 · p. 115. On the fixed category Rep(H), twists modulo gauge
-- correspond to fiber functors up to monoidal natural isomorphism. Use 5.12.8 to fix
-- the underlying functor. The tensor equation for the action of v is Δ(v)J = K(v ⊗ v).
#check BialgebraTwist
#check BialgebraTwist.gaugeBy_iff
#check BialgebraTwist.GaugeBy.counit_eq_one
#check FiniteModuleRep.twistMonoidal
#check FiniteModuleRep.exists_forget_monoidal
#check FiniteModuleRep.exists_twist
#check BialgebraTwist.actionAut
#check BialgebraTwist.fiber_iso_iff
#check BialgebraTwist.exists_fiber
#check BialgebraTwist.classification
#check BialgebraTwist.classification_mk

-- Remark 5.14.5 · p. 115. Fiber functors on Vec_G are classified up to isomorphism by H²(G,kˣ); the
-- reconstructed Hopf algebra is always the same function algebra. A nontrivial associator class obstructs
-- fiber functors.

/-! ### §5.15. Bibliographical notes -/

-- pp. 115–116. The notes cite [Taf] for finite-dimensional antipodes of unbounded order
-- and [Nic] for the characteristic-zero pointed Hopf classification with grouplikes ℤ/2ℤ.
-- For semisimple Lie algebras, [Dr2, Dr3, Ji] give the quantum R-matrix construction
-- behind the braiding on representations. These historical results are not proved here.

/-! ### §5.16. Other results -/

-- §5.16.1 · p. 117. Quantization of Lie bialgebras. A quantized enveloping algebra A is
-- a Hopf algebra in topologically free k⟦ℏ⟧-modules with A/ℏA ≅ U(𝔤). The module V⟦ℏ⟧
-- has completed tensor product (V ⊗ W)⟦ℏ⟧ with W⟦ℏ⟧. The formal quantum-group example
-- takes q = exp(ℏ/2) and Kᵢ = exp(ℏhᵢ/2).
--
-- Statement only. For finite-dimensional 𝔤 there is a duality of quantized enveloping
-- algebras with bidual A. The text relates this theory in characteristic zero to Poisson
-- formal groups. For a lift x of x₀ define δ(x₀) by reducing (Δx − Δᵒᵖx)/ℏ modulo ℏ.
-- This is independent of the lift. On 𝔤 it lands in ∧²𝔤, satisfies co-Jacobi, and is
-- a Lie algebra 1-cocycle for the adjoint action. These conditions on δ define a Lie
-- bialgebra. The pair (𝔤,δ) is the quasiclassical limit and A is its quantization.
--
-- External results, statement only. In characteristic zero Etingof and Kazhdan [EtKa1,
-- EtKa2] quantize every Lie bialgebra. The functor on Lie bialgebras over k⟦ℏ⟧ is an
-- equivalence with quantized enveloping algebras over k. The application in [EtG9]
-- classifies coconnected Hopf algebras, whose only simple comodule is the trivial one,
-- using Lie bialgebras. The quasi-Hopf analogues treat flat deformations of U(𝔤)
-- with a possibly nontrivial associator [EnH, SaS].

end Chapter05

end books.Etingof_Tensor_Categories
