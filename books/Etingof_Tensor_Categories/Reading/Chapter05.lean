module

public import CatLib.TensorCategory.Reconstruction.HopfClassification
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import CatLib.TensorCategory.CoendReconstruction.HopfClassification
public import CatLib.HopfAlgebra.Primitive.Symmetric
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

-- Remark 5.2.4 · p. 93. The reconstruction can be strengthened to a contravariant equivalence, with
-- functors compatible with the fiber functors on the categorical side.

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

-- Definition 5.3.18 · p. 97. Reversing multiplication, respectively comultiplication, gives the opposite,
-- respectively co-opposite, bialgebra. For Hopf algebras each uses the inverse antipode.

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

-- Remark 5.4.3 · p. 98. In infinite dimension the antipode may fail to be bijective. The finite comodule
-- category can then have left duals without right duals.

-- Example 5.4.4 · p. 98. The coend of algebraic representations recovers regular functions on the affine
-- group. For representations of a discrete group it gives its proalgebraic completion. In characteristic
-- zero semisimple, triangular and unipotent representations give the proreductive, prosolvable and
-- prounipotent completions; finite quotients give the profinite completion.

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

-- Example 5.5.6 · p. 100. For a primitive nth root q, the Taft algebra has dimension n², with gⁿ=1, xⁿ=0
-- and gx=q xg. Its coproduct makes g grouplike and x (1,g)-skew-primitive.

-- Example 5.5.8 · p. 100. The Nichols example of dimension 2ⁿ⁺¹ adjoins an involution to the exterior
-- algebra on n generators, acting by sign. Each generator is skew-primitive relative to the involution.

/-! ### §5.6. The quantum group Uq (sl2 ) -/

-- Definition 5.6.1 · p. 101. For q≠±1 the quotient presentation has raising and lowering generators and an
-- invertible Cartan generator; F12 opens the five relations.
#check QuantumSL2
#check QuantumSL2Generator.Relation

-- Theorem 5.6.2 · p. 101. The prescribed Hopf operations on Uq(sl₂) are unique.
-- Exercise 5.6.3 checks the relations and both convolution identities on generators.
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

-- Definition 5.6.4 · p. 101. The symmetric quantum integer [n]q is the quotient of qⁿ−q⁻ⁿ by q−q⁻¹.
-- Negating n negates the value.
#check quantumInteger
#check quantumInteger_neg

-- Remark 5.6.5 · p. 102. Writing K=qʰ heuristically gives h as the limit of (K−K⁻¹)/(q−q⁻¹) at q=1.

/-! ### §5.7. The quantum group Uq (g) -/

-- Definition 5.7.1 · p. 103. For a symmetrizable Cartan matrix, Uq(g) has Chevalley generators Eᵢ,Fᵢ,Kᵢ±¹.
-- The toral conjugation and commutator laws are supplemented by the positive and negative quantum Serre
-- relations (5.12–5.15). Use the integral Serre polynomials at roots of unity.
-- Whenever [1−aᵢⱼ]! is invertible they give precisely the printed divided-power relations.
#check QuantumGroup.Datum
#check QuantumGroup.Datum.ofFinite
#check QuantumGroup.U
#check QuantumGroup.relations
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

-- Remark 5.8.1 · p. 104. For generic q, finite-dimensional irreducibles of Uq(sl₂) are highest-weight
-- type-I modules tensored by a sign character; in rank r there are 2ʳ sign choices.

-- Definition 5.8.5 · p. 105. The quantum function algebra is the coend of the fiber functor on type-I
-- representations, equivalently the span of their matrix coefficients in the finite dual.
#check finiteDual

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
-- description over an algebraically closed field.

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

-- Remark 5.11.5 · p. 109. For a pointed Hopf algebra the coradical filtration is multiplicative and
-- antipode stable, giving an associated graded Hopf algebra.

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

-- Remark 5.13.5 · p. 114. Changing the chosen duality identification conjugates the quasi-antipode data.

-- Example 5.13.6 · p. 114. A normalized 3-cocycle on a finite group twists the associator of its function
-- algebra diagonally in the point-mass basis, realizing the twisted graded category.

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

-- pp. 115–116. Historical references for reconstruction, quantum groups and twisting.
/-! ### §5.16. Other results -/

-- §5.16.1, pp. 117–118. A quantized enveloping algebra is a topologically free Hopf deformation of U(g) over k⟦ℏ⟧. Its first-order antisymmetric coproduct induces a Lie cobracket. Statement only. Every Lie bialgebra in characteristic zero admits a functorial quantization; the text describes the application to coconnected Hopf algebras.
end Chapter05

end books.Etingof_Tensor_Categories
