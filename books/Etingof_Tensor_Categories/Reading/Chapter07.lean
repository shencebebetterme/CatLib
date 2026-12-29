/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 19:14:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.MatrixAlgebraLeft
public import CatLib.TensorCategory.Module.MatrixAlgebraConverse
public import CatLib.RepresentationTheory.Projective.PerfectInertia
public import CatLib.RepresentationTheory.Projective.SimpleReduction
public import CatLib.RepresentationTheory.Projective.ExceptionalRadical
public import CatLib.RepresentationTheory.Projective.MinimalCohomology
public import CatLib.RepresentationTheory.Projective.SimpleGroupPrimes
public import CatLib.RepresentationTheory.Projective.FullyRamifiedReduction
public import CatLib.RepresentationTheory.Projective.PSL2Prime
public import CatLib.RepresentationTheory.Projective.ElementaryReduction
public import CatLib.RepresentationTheory.Projective.CentralAction
public import CatLib.RepresentationTheory.Projective.PSLThreePrime
public import CatLib.RepresentationTheory.Projective.CentralNormalizer
public import CatLib.RepresentationTheory.Projective.CoprimeNormalizer
public import CatLib.RepresentationTheory.Projective.SymplecticRankTwo
public import CatLib.RepresentationTheory.Projective.ThreeMultiplierPrimes
public import CatLib.RepresentationTheory.Projective.ClassificationReduction
public import CatLib.RepresentationTheory.Projective.CyclicComponent
public import CatLib.RepresentationTheory.Projective.Centralizer
public import CatLib.HopfAlgebra.Weak.Ordinary
public import CatLib.TensorCategory.Reconstruction.Weak.Reconstruction
public import CatLib.TensorCategory.Reconstruction.Weak.TensorConstraints
public import CatLib.TensorCategory.Reconstruction.Weak.TensorImage
public import CatLib.TensorCategory.Module.RegularDeligneInduction
public import CatLib.TensorCategory.Module.PairCenter
public import CatLib.CategoryTheory.Monoidal.ActionEquiv
public import CatLib.TensorCategory.Module.LinearActionEquiv
public import CatLib.TensorCategory.Module.DirectSum
public import CatLib.TensorCategory.Module.BimoduleCategory
public import CatLib.TensorCategory.Module.AlgebraMorita
public import CatLib.TensorCategory.Module.FiberVec
public import CatLib.TensorCategory.Module.EnvelopingExactAction
public import CatLib.Models.GradedVec.Twist.SubgroupAlgebraIso
public import CatLib.TensorCategory.Module.Reachability
public import CatLib.TensorCategory.Module.Irreducible
public import CatLib.TensorCategory.Module.RelativeTensorNaturality
public import CatLib.TensorCategory.Module.GrothendieckGenerator
public import CatLib.HopfAlgebra.Heisenberg.HopfModules
public import CatLib.HopfAlgebra.Heisenberg.InternalHom
public import CatLib.TensorCategory.Module.ExactDual
public import CatLib.TensorCategory.Module.DualProjectors
public import CatLib.TensorCategory.Module.DualIndecomposable
public import CatLib.TensorCategory.Module.DoubleDualExact
public import CatLib.TensorCategory.Module.PostcompositionExact
public import CatLib.TensorCategory.Module.MoritaTwoEquivalence
public import CatLib.TensorCategory.Module.MoritaCompositionWitness
public import CatLib.Models.FiniteGroupRepresentations.ModuleClassification
public import CatLib.Models.FiniteGroupRepresentations.TwistClassification
public import CatLib.Models.SlTwo.ExtensionClasses
public import CatLib.TensorCategory.Module.InternalHomComparison
public import CatLib.TensorCategory.Center.Dominance
public import CatLib.TensorCategory.Center.Diagonal
public import CatLib.HopfAlgebra.QuantumDouble.Reconstruction
public import CatLib.HopfAlgebra.QuantumDouble.Canonical
public import CatLib.HopfAlgebra.QuantumDouble.Gamma
public import CatLib.HopfAlgebra.QuantumDouble.Presented
public import CatLib.HopfAlgebra.YetterDrinfeld.TensorCategory
public import CatLib.TensorCategory.Module.ExactCenterBimodule
public import CatLib.TensorCategory.Module.ExactCenterMorita
public import CatLib.TensorCategory.Center.CanonicalComparison
public import CatLib.TensorCategory.Center.Dimension
public import CatLib.TensorCategory.Module.ExactPairTensor
public import CatLib.TensorCategory.Module.BlockMorita
public import CatLib.TensorCategory.Center.RelativeDominance
public import CatLib.TensorCategory.Module.HopfBimoduleKernel
public import CatLib.TensorCategory.Module.HopfBimoduleDistinguished
public import CatLib.TensorCategory.Module.HopfBimoduleTrace
public import CatLib.HopfAlgebra.IntegralPairingTrace
public import CatLib.HopfAlgebra.CosemisimpleCharZero
public import CatLib.HopfAlgebra.QuantumDouble.Semisimple
public import CatLib.HopfAlgebra.IntegralPairingRight
public import CatLib.TensorCategory.Module.HopfBimoduleDeligne
public import CatLib.TensorCategory.Distinguished.RadfordUnitComparison
public import CatLib.TensorCategory.Module.UnimodularFrobenius
public import CatLib.TensorCategory.Module.CanonicalAlgebraPrefix
public import CatLib.FusionCategory.Dimension.BlockDimension
public import CatLib.FusionCategory.Dimension.BlockNonvanishing
public import CatLib.TensorCategory.CoendReconstruction.ForgetfulFaces
public import CatLib.TensorCategory.Module.CanonicalMultifusionFrobenius
public import CatLib.TensorCategory.Module.HochschildDegree
public import CatLib.TensorCategory.Module.HochschildMultiplication
public import CatLib.TensorCategory.Module.HochschildRightFace
public import CatLib.TensorCategory.Module.HochschildInnerFaces
public import CatLib.TensorCategory.Module.HochschildTensorIdentity
public import CatLib.TensorCategory.Module.HochschildUnit
public import CatLib.TensorCategory.Module.HochschildFiniteComparison
public import CatLib.TensorCategory.Equivariantization.CategoricalDimension
public import CatLib.TensorCategory.Module.CanonicalDimensionFusion
public import CatLib.TensorCategory.Module.CanonicalDimensionUnimodular
public import CatLib.FusionCategory.Pointed.StabilizerMultiplier
public import CatLib.FusionCategory.Dimension.TotalPositivity
public import CatLib.FusionCategory.Sphericalization.CanonicalCover
public import CatLib.FusionCategory.Dimension.MoritaConsequences
public import CatLib.FusionCategory.Morita.BimoduleCenterEquivalence
public import CatLib.FusionCategory.Rigidity.ConventionalComplex
public import CatLib.FusionCategory.Sphericalization.PositivePivot
public import CatLib.TensorCategory.Equivariantization.Dimension
public import CatLib.TensorCategory.Module.BimoduleAbelian
public import CatLib.TensorCategory.Module.GeneratorCriteria
public import CatLib.TensorCategory.Module.MatrixAlgebra
public import CatLib.TensorCategory.Module.StableRadical
public import CatLib.FusionCategory.Dimension.ModuleCategory
public import CatLib.FusionCategory.AlgebraModuleAction
public import CatLib.TensorCategory.Module.TensorFunctorReconstruction

public import CatLib.TensorCategory.Module.ModuleFunctorAdjoints
public import CatLib.TensorCategory.Module.ExactModuleConverse
public import CatLib.TensorCategory.Module.InternalHomExactness
public import CatLib.TensorCategory.Module.ExactActionProjectives
public import CatLib.TensorCategory.Module.InternalHomModuleFunctor
public import CatLib.TensorCategory.Module.InternalHomDuality
public import CatLib.TensorCategory.Module.InternalRightModules
public import CatLib.TensorCategory.Module.ActionDualAdjunction
public import CatLib.FusionCategory.Dimension.GlobalDimension
public import CatLib.TensorCategory.Pivotal.PivotalIntegrality
public import CatLib.TensorCategory.FiniteTensor
public import CatLib.NumberTheory.TotalPositivity
public import CatLib.TensorCategory.Module.ModuleFunctors

namespace books.Etingof_Tensor_Categories

open CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ## Chapter 7. Module categories -/

section Chapter07

open CategoryTheory MonoidalCategory

/-! ### §7.1. The definition of a module category -/

-- Definition 7.1.1 · p. 131. The action is a bifunctor with a pentagon and with the tensor unit
-- acting by an equivalence. Mathlib's unit isomorphism gives that equivalence.
#check MonoidalLeftAction.actionUnitNatIso

-- Definition 7.1.2 · p. 132. The formulation with a chosen unitor includes the module pentagon and
-- triangle.
#check MonoidalLeftAction

-- Proposition 7.1.3 · p. 132. Module category structures on M correspond to monoidal functors from
-- C into the endofunctors of M. Both inverse laws hold for the full monoidal structures. A left
-- action uses the monoidal opposite of the endofunctor category to account for the order of
-- composition.
#check monoidalLeftActionEquiv
#check monoidalRightActionEquiv

-- Definition 7.1.4 · p. 132. A full subcategory is stable under action by all objects.
#check IsModuleSubcategory

-- Remark 7.1.5 · p. 132. On the opposite of a right module category one obtains a left action by
-- acting with the right dual of the given object.

-- Proposition 7.1.6 · p. 133. On every left module category, the action of a
-- dual object is adjoint to the action of the original object. The Hom
-- equivalence is natural in the acting object and both module objects.
#check actionDualAdjunction
#check actionDualAdjunction_naturality

-- Definition 7.1.7 · p. 133. A bimodule category has left and right actions
-- commuting through a natural middle associator subject to the two coherence squares on p. 133.
#check BimoduleCategory
#check BimoduleCategory.rightTranslations
#check BimoduleCategory.regular

/-! ### §7.2. Module functors -/

-- Definition 7.2.1 · p. 134. A module functor has an invertible lineator compatible with the module
-- associators and unitors.
#check Functor.LeftLinear
#check ModuleFunctor

-- Definition 7.2.2 · p. 134. A module natural transformation commutes with the lineators. In diagram
-- (7.8) the lower row should read G(X ⊙ M) → X ⊙ G(M), and the right side is X ⊙ ν_M.
#check IsModuleNatTrans
#check ModuleFunctor.Hom
#check ModuleFunctor.whiskerLeft
#check ModuleFunctor.whiskerRight

-- Exercise 7.2.3 · p. 134. Compose module functors by composing their two lineators.
#check ModuleFunctor.comp
#check ModuleFunctor.comp_lineator

-- Remark 7.2.4 · p. 134. The strictification theorem for actions allows parenthesis and unit
-- constraints to be suppressed.

-- Remark 7.2.5 · p. 135. In a strict action, the component of a module functor's lineator at the
-- tensor unit is the identity.
#check Functor.LaxLeftLinear.μₗ_unitality

/-! ### §7.3. Module categories over multitensor categories -/

-- Definition 7.3.1 · p. 135. Over a multitensor category the module category is locally finite abelian
-- over k. The action is k-bilinear on morphisms and exact in its C argument.
#check LinearModuleCategory

-- Exercise 7.3.2 · p. 135. A fixed X acts exactly on M because the actions of the two
-- duals provide both adjoints. The following footnote uses Endˡ(M), the left exact functors.
#check actionLeft_exact

-- Proposition 7.3.3 · p. 135. Currying gives a bijection with exact k-linear strong
-- monoidal functors to left-exact endofunctors. Pointwise kernels and dual adjunctions
-- give the two exactness assertions of the footnote, without pointwise cokernels.
#check LeftExactEnd
#check LeftExactEnd.forget_preservesFiniteLimits
#check LeftExactEnd.TensorFunctor
#check LinearModuleStructure.obj_exact
#check LinearModuleStructure.eval_exact
#check linearModuleCategoryEquiv

-- Proposition 7.3.4 · p. 135. The componentwise action, associator and unitor give
-- M₁ × M₂ its direct-sum module structure. Concatenation gives finite length.
#check AbelianProduct.abelian
#check ObjectCompositionSeries.prod
#check AbelianProduct.locallyFinite
#check ModuleDirectSum.action
#check ModuleDirectSum.actionRight_eq
#check ModuleDirectSum.linearModuleCategory
#check ModuleDirectSum.isExactModuleAction

-- Definition 7.3.5 · p. 135. Use the product category with both componentwise structures.
-- The scopes CatLib.AbelianProduct and CatLib.ModuleDirectSum activate these instances.
#check ModuleDirectSum.action
#check ModuleDirectSum.linearModuleCategory

-- Definition 7.3.6 · p. 135. Under every module equivalence from a direct sum
-- to an indecomposable module category, one of the factors must be zero.
#check IsIndecomposableModuleCategory

/-! ### §7.4. Examples of module categories -/

-- Example 7.4.1 · p. 136. The regular left module action is tensor product. Restriction to a
-- multitensor subcategory also acts.
#check selfLeftAction

-- Example 7.4.2 · p. 136. C is a module category for C ⊠ Cᵒᵖ by (X ⊠ Y) ⊙ Z = X ⊗ Z ⊗ Y; here op
-- reverses tensor factors.
-- The formula and its exactness below are for the finite regular enveloping action.
#check HopfBimodule.exteriorActionIso
#check HopfBimodule.envelopingExactAction

-- Exercise 7.4.3 · p. 136. Convert a (C,D)-bimodule action to a C ⊠ Dᵒᵖ-action.

-- Exercise 7.4.4 · p. 136. Dualizing a (C,D)-bimodule category exchanges its two sides.

-- Example 7.4.5 · p. 136. Each block Cᵢⱼ is naturally a bimodule category for the diagonal blocks
-- Cᵢᵢ and Cⱼⱼ.

-- Example 7.4.6 · p. 136. By 7.3.3 an action on Vec amounts to a fiber functor,
-- using End(Vec) ≃ Vec by evaluation on the ground field. In the finite case the checks
-- construct the action from the functor.
#check FiniteFiberFunctor.Vec.action
#check FiniteFiberFunctor.Vec.linearModuleCategory

-- Example 7.4.7 · p. 136. A tensor functor F : C → D makes D a C-module by X ⊙ Y = F(X) ⊗ Y.
#check TensorFunctor.leftAction
#check RestrictAction.action

-- Exercise 7.4.8 · p. 136. Build the action constraints from F’s tensor and unit comparisons.
-- RestrictAction.action packages the coherence laws.
#check RestrictAction.assoc_hom
#check RestrictAction.unit_hom

-- Example 7.4.9 · p. 136. Restriction and tensor product act on projective representations.
-- The multiplier convention is ρ(g)ρ(h) = ψ(g,h)ρ(gh). For normalized ψ the same category
-- is the finite-dimensional module category of the twisted group algebra.
#check ProjectiveRep
#check ProjectiveRep.ρ_mul_apply
#check ProjectiveRep.subgroupAction
#check ProjectiveRep.algebraEquivalence
#check ProjectiveRep.linearModuleCategory

-- Example 7.4.10 · p. 137. A Vec_G-action is a coherent G-action on the abelian category.
-- In an indecomposable semisimple module category the simples form G/L. The module category
-- depends only on the class of the associator Ψ in H²(G, Map(G/L,kˣ)). Shapiro restriction
-- gives the multiplier at L. For finite G the checked presentation permits a twist ω, with
-- ω = 1 for Vec_G. Rescaling the lines realizes a coboundary change at fixed L.
#check TwistedGradedVec.exists_twistedSubgroupModuleEquivalence
#check GradedVec.SubgroupAlgebra.iso_iff_rescaling

-- Exercise 7.4.11 · p. 137. Determine equivalences by L′ = gLg⁻¹ and [ψ′] = [ψᵍ],
-- where ψᵍ(x,y) = ψ(g⁻¹xg,g⁻¹yg) for x,y in L′. The fixed-subgroup rescaling
-- criterion in 7.4.10 addresses the change of cocycle representatives.

-- Remark 7.4.12 · p. 137. The subgroup and cocycle parametrizations for indecomposable semisimple
-- module categories over Vec_G and Rep(G) agree in the examples above.

-- Example 7.4.13 · p. 137. Finite-dimensional vector spaces act by tensor product on vector spaces
-- of arbitrary dimension, illustrating the role of the finiteness hypotheses.

/-! ### §7.5. Exact module categories over finite tensor categories -/

-- Definition 7.5.1 · p. 138. For a locally finite module category, with enough projectives in C,
-- exactness asks that projective objects of C act by projective-valued functors.
#check IsExactModuleAction

-- Exercise 7.5.2 · p. 138. Translation by any object of C preserves projectives in M.
#check projective_translate

-- Remark 7.5.3 · p. 138. The projectivity condition on an action categorifies projectivity of
-- modules.

-- Example 7.5.4 · p. 138. If the unit is projective, an exact action has all objects projective.
-- For Vec this says that exact locally finite module categories are semisimple. The checked
-- equivalence isolates the projectivity argument.
#check isExactModuleAction_iff_of_projective_unit

-- Example 7.5.5 · p. 138. For the regular action, a projective P tensored with any X is
-- projective. This proves exactness in Definition 7.5.1; the left-right action is another example
-- in the book.
#check projective_tensor_right

-- Example 7.5.6 · p. 138. Restricting the regular action of D along a surjective tensor functor C →
-- D between finite multitensor categories gives an exact action.

-- Exercise 7.5.7 · p. 138. Dominance matters in 7.5.6. Let Vec act on a nonsemisimple
-- finite tensor category by restriction along the unit functor. The projective line acts by
-- the identity and therefore cannot take every object to a projective.
#check isExactModuleAction_iff_of_projective_unit

/-! ### §7.6. First properties of exact module categories -/

-- Lemma 7.6.1 · p. 139. An exact module category over a finite multitensor category has enough
-- projectives. Acting on a module object with a projective presentation of the tensor unit gives a
-- projective object mapping onto it.
#check enoughProjectives_of_exactModuleAction

-- Corollary 7.6.2 · p. 139. An exact module category with finitely many isomorphism classes of
-- simples is finite. Acting on a projective presentation of the unit supplies enough projectives.
-- Finite simple rank then gives a projective separator.
#check finiteAbelian_of_exactModuleAction

-- Lemma 7.6.3 · p. 139. Acting by a projective in an exact module category
-- splits monomorphisms. The dual-action adjunction then gives injectivity.
#check projectiveActionSplitMono
#check injective_projective_action

-- Corollary 7.6.4 · p. 139. Projectives and injectives coincide in an
-- exact module category over a finite multitensor category.
#check exactModule_projective_iff_injective

-- Remark 7.6.5 · p. 139. Such module categories are quasi-Frobenius.
-- This is precisely the equivalence of projectivity and injectivity in Corollary 7.6.4.

-- Lemma 7.6.6 · p. 139. Reachability uses arbitrary simple subquotients of translates.
-- A projective over the unit gives a translate surjecting onto that subquotient, and
-- taking the mate of the epimorphism gives the reverse relation. Move S to the target
-- by Hom(S ⊗ X,Y) ≅ Hom(X,*S ⊗ Y), using the opposite dual as in the errata.
#check ActionReachable
#check ObjectCompositionSeries.mem_factors_iff_isSubquotientOf
#check IsSubquotientOf.exists_translate_epi
#check ActionReachable.exists_translate_epi
#check ActionReachable.refl
#check ActionReachable.symm
#check ActionReachable.trans
#check actionOrbitSetoid

-- Proposition 7.6.7 · p. 140. The simples in an orbit define an exact module subcategory.
-- A projective over the unit gives a presentation in the same block. Passing to images
-- splits any union of orbits from its complement. Even with infinitely many orbits, each
-- object is a finite sum of objects from the mutually orthogonal components.
#check simpleSupportIn
#check IsActionStableSet.simple_presentation
#check HasFiniteLength.separatedPresentation
#check HasSeparatedPresentation.split
#check IsActionStableSet.split
#check ModuleDirectSum.exists_separatedEquivalence
#check actionComponent.linearModuleCategory
#check actionComponent.exact
#check actionComponent.directSum

-- Definition 7.6.8 · p. 140. The components in (7.9) are indecomposable.
-- Any two nonzero objects in the same component are connected by a nonzero
-- morphism from a translate of the first to the second.
#check ActionOrbit
#check actionComponent
#check actionComponent.translate_hom
#check actionComponent.indecomposable

-- Proposition 7.6.9 · p. 140. An additive module functor from an exact
-- module category preserves short exact sequences. A projective presenting
-- the unit acts faithfully and detects exactness in the target.
#check faithful_action_of_epi_unit
#check additive_moduleFunctor_exact

-- Remark 7.6.10 · p. 140. Under the tensor-category hypothesis of corrected §7.9.7(2), exactness
-- of all module functors into a nonzero target detects exactness of the source.

/-! ### §7.7. Module categories and Z+ -modules -/

-- Example 7.7.1 · p. 140. Modules over upper triangular two-by-two matrices form an indecomposable
-- Vec-module category whose Grothendieck module decomposes.

-- Proposition 7.7.2 · p. 141. A proper nonempty stable subset of the simple basis
-- would give a direct sum with its complement. Thus the Grothendieck module of
-- an indecomposable exact module category is irreducible as a positive based module.
#check LinearModuleCategory.grothendieckModule
#check LinearModuleCategory.positiveModuleBasis
#check LinearModuleCategory.positiveModuleBasis_entry_ne_zero_iff
#check IsIndecomposableModuleCategory.stableSet_eq_univ
#check IsIndecomposableModuleCategory.reachable
#check IsIndecomposableModuleCategory.irreducible

/-! ### §7.8. Algebras in multitensor categories -/

-- Definition 7.8.1 · p. 141. An internal algebra is a monoid object, with associativity and both
-- unit laws.
#check MonObj

-- Remark 7.8.2 · p. 142. Ind-objects allow algebras larger than the objects of C.

-- Example 7.8.3 · p. 142. The tensor unit is an algebra; functions on G with right translations and
-- graded algebras give further examples. The unit case follows by typeclass inference.
section
variable (C : Type*) [Category* C] [MonoidalCategory C]
#synth MonObj (𝟙_ C)
end

-- In parts (3)–(6), use the lines of Vec_G^ω indexed by a finite subgroup L and
-- multiply them with coefficients ψ(a,b). The corrected law is d³ψ = (ω|L)⁻¹.
-- At ω = 1 this is the usual twisted group algebra. Comodule algebras have algebra-map
-- coaction, including coideal subalgebras. Module algebras satisfy h(ab) = ∑ (h₁a)(h₂b)
-- and h1 = ε(h)1.
#check IsSubgroupAlgebraCochain
#check GradedVec.SubgroupAlgebra.multiplication_apply
#check GradedVec.SubgroupAlgebra.associative
#check GradedVec.SubgroupAlgebra.algebra

-- Example 7.8.4 · p. 142. X ⊗ X* is an internal matrix algebra: insert coevaluation for the unit
-- and contract the middle factors for multiplication.
-- Use the regular internal Hom [X,X] and its composition product.
#check ModuleInternalHom.matrixAlgebra
#check ModuleInternalHom.matrixUnit
#check ModuleInternalHom.matrixMul
#check ModuleInternalHom.matrixEval
#check ModuleInternalHom.regular
#check ModuleInternalHom.endAlgebra

-- Definition 7.8.5 · p. 142. A right A-action is a unital and associative morphism M ⊗ A → M.
#check RightModuleObject

-- Remark 7.8.6 · p. 143. The opposite dual *N of a right module N is a left module.
-- The target in (i) is *N, as corrected in the errata.
#check ModObj
#check IsModHom
#check RightModules.dualAction
#check RightModules.balanced_evaluation

-- Exercise 7.8.7 · p. 143. Prove that internal right A-modules form an abelian category.
-- In the finite case this follows in particular from 7.8.16.

-- Exercise 7.8.8 · p. 143. The right action on X ⊗ M reassociates and applies the action of M.
#check RightModules.tensorModule
#check RightModules.tensorHom

-- Exercise 7.8.9 · p. 143. Lift the ambient associator and unitor to A-linear isomorphisms.
#check RightModules.tensorModuleAssoc
#check RightModules.tensorModuleUnit

-- Proposition 7.8.10 · p. 144. Left tensor product acts on internal right
-- modules. The associator and unitor are right-linear and satisfy the action axioms.
#check RightModules.leftModuleAction
#check RightModules.tensorModule_act

-- Example 7.8.11 · p. 144. For A = X ⊗ X*, the functor Y ↦ Y ⊗ X* is an equivalence to right
-- A-modules when each object of C is a quotient of some Z ⊗ X. Over a tensor category this
-- generation condition is equivalent to X being nonzero.
#check ModuleInternalHom.regularGenerator_iff
#check ModuleInternalHom.matrixModuleEquivalence
#check ModuleInternalHom.matrixModuleEquivalence_obj

-- Lemma 7.8.12 · p. 144. The free right module on X is X ⊗ A, with action
-- induced by the multiplication of A. The free-forgetful adjunction gives the
-- Hom equivalence naturally in X and the target right module.
#check RightModules.freeAdjunction
#check RightModules.free_obj
#check RightModules.free_action

-- Remark 7.8.13 · p. 144. The underlying object of an internal module is often denoted by the same
-- letter as the module.

-- Exercise 7.8.14 · p. 144. The action gives a free presentation M ⊗ A ↠ M.
-- The unit splits this epimorphism on underlying objects.
#check RightModules.actionMap

-- Exercise 7.8.15 · p. 144. Transfer enough projectives to right modules by applying the
-- free functor to a projective presentation of the underlying object.
#check RightModules.freeAdjunction

-- Exercise 7.8.16 · p. 144. Internal right modules over an algebra in a finite multitensor
-- category form a finite abelian category.
#check RightModules.finiteAbelian

-- Definition 7.8.17 · p. 145. Morita equivalence of internal algebras means
-- equivalence of their right-module categories as C-module categories.
-- The bimodule criterion below assumes the coequalizers and preservation it uses.
#check ModuleEquivalence
#check AlgebraMoritaEquivalent
#check algebraMoritaEquivalent_iff

-- Example 7.8.18 · p. 145. Internal matrix algebras X ⊗ X* with X generating the regular module
-- category are Morita equivalent to the unit. Every algebra Morita equivalent to the unit arises
-- in this way.
-- Under a module equivalence with the unit, the image of the regular right module is
-- a generator X. Its internal endomorphism algebra X ⊗ X* recovers the original algebra.
#check ModuleInternalHom.matrixMoritaEquivalence
#check ModuleInternalHom.matrixMoritaUnit
#check ModuleInternalHom.exists_matrixAlgebra_of_moduleEquivalence
#check ModuleInternalHom.exists_matrixAlgebra_of_morita

-- Exercise 7.8.19 · p. 145. Over Vec, take A = k[ε]/(ε²). The simple quotient has no
-- module section: the annihilator of ε is (ε). Thus the module category fails 7.5.4.

-- Definition 7.8.20 · p. 145. For C with enough projectives, an algebra is
-- exact when its category of right modules is an exact C-module category.
section
variable (C : Type*) [Category* C] [MonoidalCategory C] [EnoughProjectives C]
#check fun (A : Mon C) => IsExactModuleAction C (RightModules A.X)
end

-- Exactness is invariant under Morita equivalence. A module equivalence transports
-- translates up to isomorphism and preserves and reflects projectivity.
#check ModuleEquivalence.exact_iff

-- Definition 7.8.21 · p. 145. The relative tensor of a right and a left module coequalizes their
-- actions.
#check relativeTensor

-- Exercise 7.8.22 · p. 145. Contracting with the regular module gives M ⊗_A A ≅ M
-- and A ⊗_A N ≅ N. The checked unitors are for bimodules.
#check Bimod.rightUnitorBimod
#check Bimod.leftUnitorBimod

-- Exercise 7.8.23 · p. 145. The relative tensor product is right exact in each variable.

-- Lemma 7.8.24 · p. 145. For right A-modules M and N (as in the errata), maps
-- M ⊗_A *N → X correspond to A-linear maps M → X ⊗ N. The duality bijection
-- takes the balancing relation precisely to right linearity.
#check RightModules.balanced_iff_rightLinear
#check RightModules.relativeTensorHomEquiv
#check RightModules.relativeTensorHomLinearEquiv
#check RightModules.relativeTensorHomEquiv_naturality
#check RightModules.tensorDualAdjunction

-- Definition 7.8.25 · p. 145. A bimodule has a left action, a right action and a compatibility law
-- between them.
#check Bimod

-- Remark 7.8.26 · p. 146. A bimodule in a general multitensor category uses the two actions
-- directly; forming A ⊗ Bᵒᵖ would require extra structure.

-- Exercise 7.8.27 · p. 146. Compose (A,B)- and (B,C)-bimodules over the middle algebra
-- B to obtain an (A,C)-bimodule.
#check Bimod.tensorBimod

-- Exercise 7.8.28 · p. 146. Construct the coherent bimodule associator and unitors.
-- The bicategory uses coequalizers preserved by tensoring on both sides.
#check Bimod.associatorBimod
#check Bimod.monBicategory

-- Definition 7.8.29 · p. 146. Separability is the existence of a section of multiplication that is
-- simultaneously left and right A-linear.
#check IsSeparableAlgebraObject

-- Proposition 7.8.30 · p. 146. Right modules over a separable algebra in a fusion category form a
-- semisimple category. The separation of the module monad splits every module over the separable
-- algebra.
#check RightModules.semisimple_of_fusion

-- Remark 7.8.31 · p. 146. A separable algebra in a fusion category is exact.
-- Apply 7.8.30 and the criterion of Example 7.5.4 to its semisimple module category.
#check RightModules.exactAction_of_separable

-- Exercise 7.8.32 · p. 147. In the smash product, (a # h)(b # g) = ∑ a(h₁b) # h₂g.
-- Recover the semidirect product for kG and compare internal A-modules with A # H-modules.
#check SmashProductPresentation.moduleEquivalence

/-! ### §7.9. Internal Homs in module categories -/

-- Remark 7.9.1 · p. 147. Internal Homs may live only in the ind-completion when C is infinite.

-- Definition 7.9.2 · p. 147. The internal Hom represents X ↦ Hom_M(X ⊙ m,n); evaluation corresponds
-- to its identity map.
#check ModuleInternalHom
#check ModuleInternalHom.eval
#check ModuleInternalHom.exists_rep

-- Exercise 7.9.3 · p. 147. Prove left exactness of the represented internal Hom in each
-- variable. Corollary 7.9.6 gives exactness when the module category is exact.

-- Lemma 7.9.4 · p. 147. The representing bijection gives (7.23). Acting on
-- the target tensors the internal Hom on the left, while acting on the source
-- tensors it on the right by the dual. At the unit this gives (7.24).
#check Functor.RepresentableBy.homEquiv
#check ModuleInternalHom.homActEquiv
#check ModuleInternalHom.actTargetIso
#check ModuleInternalHom.actSourceIso

-- Corollary 7.9.5 · p. 148. Fixing the source gives a module functor on the
-- chosen internal Homs. The comparison and its inverse satisfy naturality,
-- associativity and unit compatibility.
#check ModuleInternalHom.moduleFunctor
#check ModuleInternalHom.moduleFunctor_obj

-- Corollary 7.9.6 · p. 148. On an exact module category the represented internal Hom
-- takes short exact sequences in either variable to short exact sequences.
#check ModuleInternalHom.shortExact_source
#check ModuleInternalHom.shortExact_target

-- Proposition 7.9.7 · p. 148. Part (1) tests exactness using the internal Hom in its target
-- variable. For (2), the authors’ erratum requires a tensor category. Finiteness supplies the
-- internal Homs and §4.3.8(i) gives a simple unit. Hence one nonzero object of the target detects
-- exactness.
#check ModuleInternalHom.exactAction_of_internalHom_exact
#check exactAction_of_moduleFunctors_exact
#check TensorCategory.exactAction_of_moduleFunctors_exact
-- In the multitensor generality of §7.9, (2) has a counterexample. Let Vec × Vec act
-- on finite modules over k[ε]/(ε²) through the first factor and on Vec through the
-- second. The first unit summand acts as identity on the source and zero on the target.
-- Thus every module functor is zero and exact. The acting unit is projective, but the
-- source contains the nonprojective simple k: the quotient k[ε]/(ε²) → k has no
-- module section, since all elements annihilated by ε belong to its kernel.
#check moduleFunctor_shortExact_of_disjoint_support

-- Example 7.9.8 · p. 149. For right A-modules, [M,N] = (M ⊗_A *N)*. Indeed
-- Hom_A(X ⊗ M,N) ≃ Hom_C(X ⊗ (M ⊗_A *N),1) by balancing and duality.
-- The resulting internal Hom is a subobject of N ⊗ M*. The text also characterizes
-- exactness of A by biexactness of the relative tensor product and of its dual version.
-- The check gives the balancing equivalence used for the formula.
#check RightModules.relativeTensorHomEquiv

-- Exercise 7.9.9 · p. 149. Compose internal Homs by evaluation. Check associativity,
-- the two unit identities and compatibility with translations. Thus [M,N] is a right
-- [M,M]-module and [M,−] becomes a module functor with values in these modules.
#check ModuleInternalHom.endAlgebra
#check ModuleInternalHom.comparison
#check ModuleInternalHom.comparisonLineator

-- Example 7.9.10 · p. 149. When D is a C-module through a tensor functor F with right adjoint I,
-- the internal Hom [1,Y] is I(Y).
#check TensorFunctor.unitInternalHom
#check TensorFunctor.unitInternalHom_eval
#check TensorFunctor.inducedUnitAlgebra

-- Example 7.9.11 · p. 150. For the fiber functor on representations of a finite-dimensional H,
-- the internal endomorphisms of k form the convolution algebra H* with right translations.
#check FiniteModuleRep.dualInternalHom
#check FiniteModuleRep.dualInternalHom_endAlgebra
#check FiniteModuleRep.dualEquiv_action
#check FiniteModuleRep.dualEquiv_mul

-- Definition 7.9.12 · p. 150. The canonical algebra is the internal
-- endomorphism algebra of 1 for the C ⊠ Cᵒᵖ action on C.
-- Use endAlgebra on the internal Hom witness at the unit in this action.
#check HopfBimodule.internalHom
#check ModuleInternalHom.endAlgebra

-- Remark 7.9.13 · p. 150. For Rep(H) the canonical algebra is H* with its two translation actions.

-- Example 7.9.14 · p. 150. For multifusion C the canonical algebra has underlying object ⨁_X X ⊠
-- *X, one summand per simple class.
#check CanonicalAlgebra.exteriorDecomposition

/-! ### §7.10. Characterization of module categories in terms of algebras -/

-- Theorem 7.10.1 · p. 150. If [m,−] is right exact and each object is a quotient of X ⊙ m for some
-- X, then [m,−] is an equivalence to right modules over [m,m]. The quotient hypothesis makes
-- evaluation epic. Monadic reconstruction then gives an equivalence of module categories.
#check ModuleInternalHom.epi_eval_of_generator
#check ModuleInternalHom.reconstructionOfGenerator

-- Example 7.10.2 · p. 151. For a generator X of the regular module category, Y ↦ Y ⊗ X* gives an
-- equivalence to right modules over X ⊗ X*, and Y ↦ X ⊗ Y gives the equivalence to left modules.
-- Both use the generator hypothesis. The second is a right C-module equivalence,
-- expressed as a left module equivalence for the reversed tensor product.
#check ModuleInternalHom.matrixModuleEquivalence
#check ModuleInternalHom.matrixModuleEquivalence_obj
#check ModuleInternalHom.matrixLeftComparison_action
#check ModuleInternalHom.matrixLeftModuleEquivalence
#check ModuleInternalHom.matrixLeftModuleEquivalence_obj
#check ModuleInternalHom.matrixLeftEquivalence
#check ModuleInternalHom.matrixLeftEquivalence_map

-- Exercise 7.10.3 · p. 152. The functor [m,−] is exact for projective m and also for
-- arbitrary m in an exact module category. The adjunction gives left exactness.
#check ModuleInternalHom.preservesFiniteColimits_of_projective
#check ModuleInternalHom.preservesFiniteColimits_of_exactAction

-- Exercise 7.10.4 · p. 152. For exact M the generator hypothesis of 7.10.1 means that
-- each simple object occurs as a composition factor of some translate of m.
#check ModuleInternalHom.generator_iff_composition_factors

-- Corollary 7.10.5 · p. 152. A projective separator presents a finite module category
-- by modules over its internal endomorphism algebra. For an exact module category one
-- can use any positive Grothendieck generator m and the algebra [m,m].
#check ModuleInternalHom.preservesFiniteColimits_of_projective
#check ModuleInternalHom.preservesFiniteColimits_of_exactAction
#check ModuleInternalHom.exists_moduleEquivalence_of_finite
#check PositiveModuleBasis.Generates
#check LinearModuleCategory.generates_iff_simple_factors
#check ModuleInternalHom.generator_iff_positive
#check ModuleInternalHom.exists_moduleEquivalence_of_positive_generator

-- Exercise 7.10.6 · p. 152. Realize an indecomposable exact algebra as [m,m] for a
-- nonzero object in an exact indecomposable module category. Prove uniqueness of the
-- category with its chosen object up to equivalence.

-- Corollary 7.10.7 · p. 152. For finite-dimensional H, the Heisenberg double H* # H acts as the
-- full matrix algebra on H*. Restricting along the two factors gives the equivalence from Vec
-- to internal left H*-modules in Rep(H) by V ↦ V ⊗ H*, with the indicated actions and maps.
#check HeisenbergDouble.endEquiv
#check HeisenbergDouble.endEquiv_tmul
#check HeisenbergDouble.tmul_mul_tmul_of_comul
#check HeisenbergDouble.presentation
#check SmashProductPresentation.moduleEquivalence
#check HopfModules.equivalence
#check HopfModules.action_tmul
#check HopfModules.smul_tmul
#check HopfModules.map_tmul

-- Definition 7.10.8 · p. 152. A Hopf module here is a left H*-module object in left H-modules
-- for the translation action on H*.
#check HopfModules

-- Definition 7.10.9 · p. 152. H* # H, with this action, is the Heisenberg double.
#check HeisenbergDouble
#check HeisenbergDouble.linearEquiv

-- Exercise 7.10.10 · pp. 152–153. The pairing λ(xh) is perfect for nonzero λ. Normalize λ(I)
-- to one and expand endomorphisms in rank-one operators to compute their trace.
#check IntegralPairing.form_bijective
#check IntegralPairing.apply_leftIntegral_ne_zero
#check IntegralPairing.apply_rightIntegral_ne_zero
#check IntegralPairing.expand_left
#check IntegralPairing.expand_right
#check IntegralPairing.trace_antipode_sq_right
#check IntegralPairing.exists_normalized_pair
#check IntegralPairing.integral_expansion
#check IntegralPairing.trace_eq
#check IntegralPairing.trace_antipode_sq

-- Remark 7.10.11 · p. 153. The fundamental theorem extends to arbitrary Hopf algebras, using a
-- compatible left-module and right-comodule structure in place of the dual algebra.

-- Exercise 7.10.12 · p. 153. Extend the fundamental theorem for Hopf modules to
-- arbitrary Hopf algebras without assuming finite dimension.

/-! ### §7.11. Categories of module functors -/

-- Proposition 7.11.1 · p. 154. Right-exact module functors between right-module categories over A
-- and B are realized by tensoring over A with (A,B)-bimodules. In particular the functor category
-- is abelian. Evaluation at the regular module inverts relative tensor product. Left actions on
-- right modules give abelianness.
#check tensorByBimodule.bimoduleEquivalence
#check tensorByBimodule.functorCategoryAbelian

-- Exercise 7.11.2 · p. 154. Over C with enough projectives, module functors between
-- finite exact module categories have finite length. The finite C case follows from 7.11.6.

-- Lemma 7.11.3 · p. 154. Over a multitensor category with enough projectives, composition is
-- biexact for three finite exact module categories. Both pre- and postcomposition have left and
-- right adjoints induced by module adjunctions.
#check additive_moduleFunctor_exact
#check RightExactModuleFunctor.composition_biexact

-- Lemma 7.11.4 · p. 154. Between finite exact module categories every additive k-linear
-- module functor has both adjoints. The proof gives this for any locally finite target.
#check moduleFunctor_hasAdjoints

-- Corollary 7.11.5 · p. 154. Module functors between finite exact module categories preserve
-- projective objects. A projective in the source splits off the action of a projective presenting
-- the unit.
#check moduleFunctor_preservesProjectives

-- Proposition 7.11.6 · p. 154. For finite multitensor C the category of module functors between
-- two finite exact module categories is finite abelian. The bimodule presentation also works
-- for right-exact functors between finite modules without the exact action hypothesis.
#check RightExactModuleFunctor.exists_presentation
#check RightExactModuleFunctor.finiteBimodules
#check RightExactModuleFunctor.abelian
#check RightExactModuleFunctor.finiteAbelian

/-! ### §7.12. Dual tensor categories and categorical Morita equivalence -/

-- Throughout §7.12, C is finite multitensor and its module categories M and N are finite and exact.

-- Exercise 7.12.1 · p. 155. The adjoints give duals of a module endofunctor.
-- In constructing the right adjoint’s module structure move X from target to source
-- using X* ⊗ −, as in the corrected proof. Unit and counit give the duality maps.
#check moduleFunctor_hasAdjoints
#check RightExactModuleFunctor.dualRigid

-- Definition 7.12.2 · p. 155. The dual tensor category C*_M consists of module endofunctors of M
-- with composition as tensor product. Module adjoints give left and right duals (Exercise 7.12.1).
#check DualModuleCategory
#check RightExactModuleFunctor
#check RightExactModuleFunctor.dualRigid
#check DualModuleCategory.finiteMultitensorOfExact

-- Example 7.12.3 · p. 155. Right tensoring describes the dual of the regular module category as the
-- tensor-reverse of C.
#check ModuleFunctor.regularDualEquivalence

-- Remark 7.12.4 · p. 155. The dual plays the role of the endomorphism ring of a module.

-- Remark 7.12.5 · p. 155. For M = Mod_C(A), its dual is A-bimodules with the reverse of their
-- relative tensor product. The balanced product on bimodules is available in Mathlib.
#check Bimod.tensorBimod

-- Lemma 7.12.6 · p. 155. The identity module functor is the sum of the simple projectors
-- onto the indecomposable components. On an object of component j, projector i is the identity
-- if i = j and zero otherwise. The dual of a nonzero indecomposable module is finite tensor.
#check DualModuleCategory.unitEndEquiv
#check DualModuleCategory.unitEndEquiv_symm_app
#check MultiringCategory.exists_simple_projectors
#check DualModuleCategory.unit_projectors
#check DualModuleCategory.finiteTensorOfExact

-- Lemma 7.12.7 · p. 156. An exact module category is exact over its dual. Evaluation of a
-- projective module functor at any object is projective, by the adjunction for precomposition.
#check RightExactModuleFunctor.projective_obj
#check DualModuleCategory.linearModuleCategory
#check DualModuleCategory.isExactModuleAction

-- Example 7.12.8 · p. 156. For right A-modules M,N the internal Hom for the dual action is the
-- A-bimodule *M ⊗ N.

-- Definition 7.12.9 · p. 156. Every simple unit summand acts nontrivially. Equivalently, all
-- nonzero objects act nontrivially, or some orbit functor X ↦ X ⊙ m is faithful.
#check IsFaithfulModuleCategory
#check isFaithfulModuleCategory_iff_nonzero_action
#check isFaithfulModuleCategory_iff_exists_faithful_actionRight

-- Remark 7.12.10 · p. 156. The subsequent duality statements assume faithfulness.

-- Theorem 7.12.11 · p. 156. The canonical action is a tensor equivalence with the double dual
-- for a faithful module category. Rank-one functors recover transformations on translations.
-- The counit of a faithful orbit gives a presentation of the unit. Its cokernel realizes
-- each object of the double dual as a translation, even when the presentation does not split.
#check DualModuleCategory.doubleDualAction
#check DualModuleCategory.rankOneComparison
#check DualModuleCategory.doubleDualFullyFaithfulOfFaithfulOrbit
#check DualModuleCategory.doubleDualEssSurjOfFaithfulOrbit
#check DualModuleCategory.doubleDualIsEquivalenceOfFaithful

-- Remark 7.12.12 · p. 157. The double-dual equivalence is the counterpart of the double centralizer
-- theorem for faithful projective modules.

-- Corollary 7.12.13 · p. 157. Over a finite tensor category an exact module category is
-- indecomposable over its dual. Given any nonzero X and arbitrary Y, a rank-one module
-- endofunctor sends X onto Y by an epimorphism.
#check DualModuleCategory.exists_translate_epi_of_nonzero
#check DualModuleCategory.indecomposable

-- Proposition 7.12.14 · p. 157. The dual acts exactly on Fun_C(M₁,M) by postcomposition.
-- Precomposition by a fixed module functor preserves projective objects by its exact right adjoint.
#check DualModuleCategory.postcompositionAction
#check RightExactModuleFunctor.precompose_projective
#check DualModuleCategory.postcompositionLinearModuleCategory
#check DualModuleCategory.postcompositionExact

-- Remark 7.12.15 · p. 157. Exact module categories, module functors and their compatible
-- transformations constitute a 2-category.

-- Theorem 7.12.16 · p. 157. For faithful exact M, N ↦ Fun_C(M,N) gives a 2-equivalence from
-- finite exact C-modules to finite exact modules over the reverse dual. Postcomposition gives
-- the functors on Hom categories. For a target R the inverse uses Fun_D(Fun_C(M,C),R), where
-- D is the reverse dual. The final theorem collects both criteria in one universe.
#check DualModuleCategory.moritaImage
#check DualModuleCategory.moritaHom
#check DualModuleCategory.moritaHomUnitIso
#check DualModuleCategory.moritaHomCompIso
#check DualModuleCategory.moritaHomCompIso_natural_left
#check DualModuleCategory.moritaHomCompIso_natural_right
#check DualModuleCategory.moritaHom_associativity
#check DualModuleCategory.moritaHom_left_unitality
#check DualModuleCategory.moritaHom_right_unitality
#check DualModuleCategory.moritaHomEquivalence
#check DualModuleCategory.moritaSecondDual_isEquivalence
#check DualModuleCategory.moritaObjectEquivalence
#check DualModuleCategory.moritaEssentiallySurjective
#check DualModuleCategory.moritaTwoEquivalence

-- Definition 7.12.17 · p. 157. Two finite multitensor categories are categorically Morita equivalent
-- when an exact module category for C has a dual tensor equivalent over k to the monoidal reverse of D.
-- The witness keeps the module action, exactness and a strong monoidal equivalence.
#check MoritaDualEquivalence
#check AreCategoricallyMoritaEquivalent

-- Proposition 7.12.18 · p. 158. Categorical Morita equivalence is an equivalence relation on
-- finite tensor categories. Finiteness and faithfulness of the module witnesses follow from
-- the scalar unit of the partner. Apply the second dual to reverse a comparison and use
-- the 2-equivalence of 7.12.16 on objects and endofunctors to compose comparisons.
#check areCategoricallyMoritaEquivalent_refl
#check AreCategoricallyMoritaEquivalent.exists_finite_faithful
#check AreCategoricallyMoritaEquivalent.symm_of_finiteTensor
#check AreCategoricallyMoritaEquivalent.trans_of_finiteTensor

-- Example 7.12.19 · p. 158. The dual of Vec_G relative to Vec is Rep(G).

-- Corollary 7.12.20 · p. 158. Every nonzero indecomposable exact Rep(G)-module category
-- for finite G over an algebraically closed field is equivalent to Repψ(H). The Morita
-- argument uses modules over Fun(G,k). Translation grades the endomorphisms of a simple
-- module's carrier. The support is H, and a homogeneous basis gives the multiplier ψ.
-- The nonzero condition is explicit since CatLib's indecomposability test allows zero.
#check FiniteGroupRepresentations.finiteTensorCategory
#check FiniteGroupRepresentations.exists_projective_separator
#check FiniteGroupRepresentations.ModuleFrame.frame_spans
#check FiniteGroupRepresentations.ModuleFrame.degree_independent
#check FiniteGroupRepresentations.ModuleFrame.degree_spans
#check FiniteGroupRepresentations.ModuleFrame.exists_basis
#check FiniteGroupRepresentations.ModuleFrame.col_covariance
#check ProjectiveRep.homModuleEquivalence
#check FiniteGroupRepresentations.exists_projectiveRep_equivalence

-- Definition 7.12.21 · p. 159. A multiplier is nondegenerate when its twisted group
-- algebra is simple. A group of central type admits one. Normalization preserves the
-- cohomology class, so choosing normalized multipliers loses no classes.
#check ProjectiveRep.TwistedGroupAlgebra
#check ProjectiveRep.Nondegenerate
#check IsCentralType
#check isCentralType_iff
#check ProjectiveRep.cohomologyClass_normalize
#check ProjectiveRep.exists_normalized_of_class
#check IsCentralType.card_isSquare

-- Exercise 7.12.22 · pp. 159–160. (i–ii) Assume char(k) ∤ |A|. The evaluation
-- cocycle on A ⊕ A∨ generalizes to ψ((k,f),(l,g)) = f(π(l)) on K ⋉ A∨ for a bijective
-- 1-cocycle π. Use (k,f)(l,g) = (kl,(f ∘ l)g) and pull functions back along
-- a ↦ k⁻¹(a−π(k)). Prove nondegeneracy.
-- (iii–v) Characterize nondegeneracy by regularity of the conjugation representation
-- and by nontriviality of y ↦ ψ(x,y)/ψ(y,x) on C_L(x) for each x ≠ 1.
-- (vi–vii) In characteristic different from p, construct a nondegenerate multiplier
-- for the exponential group of a quasi-Frobenius Lie algebra over 𝔽ₚ of class < p−1
-- for p odd. Give nonabelian examples. The check covers the obstruction in (v).
#check ProjectiveRep.exists_noncommuting_lift

-- Theorem 7.12.23 · p. 160. Every finite group of central type is solvable.
-- Partial proof. Footnote 5 passes to the quotient by a cyclic center.
-- A faithful irreducible lift has degree squared equal to the center index.
-- Conjugation forces a nontrivial projective commutator on each
-- nonidentity centralizer. This gives the solvability criterion below.
-- Passman's restriction argument preserves the original nondegenerate
-- multiplier on Hall subgroups, in particular on all Sylow subgroups.
-- For a perfect subgroup with disjoint distinct conjugates, the
-- Liebler–Yellen argument also forces nondegeneracy on its abelian
-- Sylow p-subgroups when p does not divide the outer automorphism
-- group order. This excludes nontrivial cyclic and nonsquare cases.
-- For every normal N, projective Clifford theory constructs a subgroup
-- I of G/N of central type with |N| = [G/N : I] d². For perfect N
-- this index divides the order of Out(N). Induction reduces a possible
-- counterexample to a nonabelian simple section without the stated Hall
-- obstruction or one occurring in the automorphisms of an abelian
-- p-group with a solvable subgroup of p-power index in the section.
-- In a smallest counterexample each minimal abelian normal subgroup A
-- has centralizer equal to the solvable radical. The inertia index is
-- |A|, and the character cocycle stays nonprincipal on every nonsolvable
-- subgroup of the faithful quotient. This proves the radical is abelian
-- if all normal nilpotent subgroups are abelian.
-- Howlett–Isaacs 7.3 now needs only their §2 prime theorem on simple
-- sections of G. The test holds for the alternating groups, the
-- simple PSL, PSU and PSp families and the listed orders. In the
-- unitary case the proof uses a cyclic Singer subgroup and an index
-- bound from a hyperbolic embedding or the two opposite root groups.
-- By Wielandt, among three distinct prime divisors passing
-- the multiplier test at least one passes the index test. Burnside
-- supplies three primes when the multiplier is trivial. In any
-- exceptional section, outside two primes every prime divisor has
-- noncyclic Sylow subgroups and fails the central extension test.
-- The last adapter transports a classification of concrete groups in
-- Type 0 to every universe. The classification and the remaining
-- prime tests on its models are explicit hypotheses.
-- For the radical step, Frattini's argument gives a proper normalizer
-- N(P) supplementing a nilpotent p′-group K. Here P fixes Z(K).
-- Lift to a central extension and pass to a minimal central section.
-- If the character extends, its inertia group gives a smaller problem
-- with the same regularity test. Both fixed and moved sections work.
-- For nondegenerate pairing split off the orthogonal complement.
-- Fixed sections descend directly. On moved sections a paired orbit
-- product bounds the scalar obstruction by a sign, so sections of
-- odd order descend as well. In the elementary abelian 2-case we
-- split off a fixed subspace for a central section of the action.
-- On the moved summand a trace identity and a determinant calculation
-- force the projective lifts to commute. Induction handles the fixed
-- summand. Averaging now proves full ramification on the normalizer,
-- so the solvable radical of a minimal counterexample is nilpotent.
#check IsCentralType.exists_projective_basis
#check IsCentralType.exists_cyclic_central_extension
#check ProjectiveRep.character_extensionRepresentation_ne_zero_iff
#check IsCentralType.card_ne_zero_in_field
#check ProjectiveRep.exists_noncommuting_lift
#check IsCentralType.not_isCyclic_centralizer
#check IsCentralType.isSolvable_of_cyclic_centralizers
#check ProjectiveRep.card_dvd_index_mul_degree_sq
#check ProjectiveRep.nondegenerate_restrict_of_coprime
#check IsCentralType.of_coprime_index
#check IsCentralType.sylow
#check IsCentralType.not_isCyclic_sylow
#check ProjectiveRep.commutatorCharacter
#check ProjectiveRep.commutatorScalar_perfect
#check ProjectiveRep.normalizer_power
#check ProjectiveRep.commute_of_hall_radical
#check ProjectiveRep.nondegenerate_abelian_component
#check IsCentralType.abelian_hall_component
#check IsCentralType.abelian_sylow_perfect_normal
#check IsCentralType.dvd_outer_of_cyclic_sylow
#check IsCentralType.excludes_simple_normal
#check IsCentralType.excludes_nonsquare_simple_normal
#check exists_component_or_normal_pgroup
#check IsCentralType.exists_inertia
#check IsCentralType.perfect_inertia
#check IsCentralType.dvd_outer_of_odd_valuation
#check IsCentralType.solvable_inertia_alternative
#check IsCentralType.pgroup_inertia_alternative
#check HasHallObstruction
#check HasSolvableIndexAction
#check IsCentralType.exists_exceptional_simple_section
#check IsCentralType.isSolvable_of_simple_sections
#check IsCentralType.excludes_cyclic_sylow_section
#check IsCentralType.excludes_cyclic_sylow_component
#check SatisfiesMp.of_cyclic
#check satisfiesMp_iff_central
#check IsCentralType.excludes_sylow_section
#check IsCentralType.exists_minimal_counterexample
#check ProjectiveRep.Clifford.support_formula
#check IsCentralType.MinimalCounterexample.scalar_inertia
#check IsCentralType.MinimalCounterexample.radical_eq_centralizer
#check IsCentralType.MinimalCounterexample.exists_nonprincipal_character
#check IsCentralType.MinimalCounterexample.nontrivial_character_H1
#check IsCentralType.MinimalCounterexample.abelian_radical
#check IsCentralType.MinimalCounterexample.nonabelian_normal_pgroup
#check SatisfiesCp
#check HasHowlettIsaacsPrime
#check HasHowlettIsaacsPrime.of_factorial
#check HasHowlettIsaacsPrime.alternating
#check HasHowlettIsaacsPrime.of_table
#check HasHowlettIsaacsPrime.of_mulEquiv
#check HasHowlettIsaacsPrime.psl2
#check HasHowlettIsaacsPrime.psl33
#check HasHowlettIsaacsPrime.psl3
#check HasHowlettIsaacsPrime.psl_of_four_le
#check HasHowlettIsaacsPrime.psl
#check HasHowlettIsaacsPrime.projectiveSpecialLinearGroup
#check HasHowlettIsaacsPrime.symplectic
#check HasHowlettIsaacsPrime.psp
#check CatLib.Unitary.exists_singer_subgroup
#check CatLib.Unitary.hyperbolic_degree
#check CatLib.Unitary.three_degree_cube
#check CatLib.Unitary.card_psu_four_two
#check CatLib.Unitary.card_psu_five_two
#check HasHowlettIsaacsPrime.unitary_of_four_le
#check HasHowlettIsaacsPrime.unitary_three
#check HasHowlettIsaacsPrime.of_psu
#check HasHowlettIsaacsPrime.projectiveSpecialUnitaryGroup
#check wielandt_indices
#check satisfiesCp_of_three
#check exists_index_prime
#check HasHowlettIsaacsPrime.of_three
#check HasHowlettIsaacsPrime.of_three_cyclic
#check HasHowlettIsaacsPrime.of_trivial_multiplier
#check exists_radical_section
#check IsCentralType.MinimalCounterexample.not_satisfiesCp
#check IsCentralType.MinimalCounterexample.component_primes
#check IsCentralType.MinimalCounterexample.exceptional_component_or_pgroup
#check HasRadicalSupplements
#check IsCentralType.MinimalCounterexample.nilpotent_radical
#check IsCentralType.MinimalCounterexample.exceptional_component
#check IsCentralType.isSolvable_of_howlett_isaacs
#check exists_nonnilpotent_layer
#check exists_normal_nilpotent_complement
#check normalizer_sup_complement
#check IsCentralType.MinimalCounterexample.failed_normalizer
#check IsCentralType.isSolvable_of_normalizers
#check ProjectiveRep.isSimpleRing_iff_no_regular
#check ProjectiveRep.InvariantWeight
#check ProjectiveRep.NoRegularCosets
#check IsCentralType.exists_relative_lift
#check ProjectiveRep.isCentralType_of_no_regular_cosets
#check ProjectiveRep.WeightInertia.noRegularCosets_iff
#check ProjectiveRep.InvariantWeight.exists_extension
#check ProjectiveRep.InvariantWeight.exists_weightInertia_of_coprime
#check ProjectiveRep.InvariantWeight.pairing_dichotomy
#check exists_central_chief_section
#check coprime_section_dichotomy
#check ProjectiveRep.CoprimeWeight.scalar_descent
#check ProjectiveRep.CoprimeWeight.exists_fully_ramified_failure
#check ProjectiveRep.NoRegularCosets.isSquare
#check IsCentralType.normalizer_of_squarefree
#check IsCentralType.FullyRamifiedNormalizers
#check IsCentralType.isSolvable_of_fully_ramified
#check ProjectiveRep.InvariantWeight.exists_orthogonal
#check ProjectiveRep.InvariantWeight.commutator_sq
#check ProjectiveRep.InvariantWeight.commutator_odd
#check ProjectiveRep.InvariantWeight.commutator_central
#check ProjectiveRep.CoprimeWeight.odd_orthogonal_descent
#check ProjectiveRep.CoprimeWeight.elementary_full
#check ProjectiveRep.CoprimeWeight.exists_elementary_failure
#check IsCentralType.normalizer_of_not_four_dvd
#check IsCentralType.ElementaryTwoNormalizers
#check IsCentralType.isSolvable_of_elementary_two
#check ProjectiveRep.CoprimeWeight.mem_of_regular_central
#check exists_cyclic_central_section
#check ProjectiveRep.InvariantWeight.exists_fixed_orthogonal
#check ProjectiveRep.InvariantWeight.exists_regular_split
#check ProjectiveRep.InvariantWeight.exists_model
#check ProjectiveRep.WeightModel.exists_implementer
#check ProjectiveRep.WeightModel.Implements.trace_ne
#check ProjectiveRep.WeightModel.scalar_of_odd
#check ProjectiveRep.WeightModel.exists_commuting_pair
#check ProjectiveRep.WeightModel.mem_of_commuting_implementer
#check ProjectiveRep.CoprimeWeight.elementary_normalizer
#check ProjectiveRep.CoprimeWeight.normalizer_ramified
#check IsCentralType.elementary_two
#check IsCentralType.normalizer_of_coprime
#check IsCentralType.MinimalCounterexample.radical_nilpotent
#check IsCentralType.isSolvable_of_prime_theorem
#check IsCentralType.exists_section_without_prime
#check IsCentralType.exists_multiplier_obstruction
#check IsCentralType.isSolvable_of_section_primes
#check exists_index_exception_pair
#check SimpleSectionObstruction
#check simpleSectionObstruction_of_no_prime
#check IsCentralType.exists_obstructed_section
#check IsCentralType.isSolvable_of_remaining_sections
#check IsCentralType.isSolvable_of_classification

-- Corollary 7.12.24 · p. 160. Twists of kG up to gauge correspond bijectively to
-- conjugacy classes of pairs (H,[ψ]) with [ψ] nondegenerate. The forward map uses
-- 5.14.4 and 7.12.20. For the inverse, the simple twisted group algebra gives Vec,
-- and the action recovers the fiber functor. Translating the regular module accounts
-- for conjugating H, and rescaling the basis changes ψ by a coboundary.
#check FiniteGroupRepresentations.twistFiberClassification
#check ProjectiveRep.nondegenerate_iff
#check ProjectiveRep.conjugate_iff_cohomologyClass
#check ProjectiveRep.Conjugate.equivalence
#check ProjectiveRep.conjugate_of_equivalence
#check FiniteFiberFunctor.vecEquivalence_iff
#check OrbitHom.exists_fiber
#check ProjectiveRep.Pair.Classes
#check FiniteGroupRepresentations.RealizesPair
#check FiniteGroupRepresentations.twistPairClassification
#check FiniteGroupRepresentations.twistPairClassification_eq_iff
#check FiniteGroupRepresentations.twistPairClassification_symm_eq_iff

-- Example 7.12.25 · p. 160. The crossed product by a finite group action is categorically Morita
-- equivalent to the equivariantization. On the regular module category use the corrected
-- action (X ⊠ g) ⊙ V = X ⊗ T_g(V).

-- Example 7.12.26 · p. 160. For the fiber functor on Rep(H), the relative dual is Rep(H*ᶜᵒᵖ).
-- With the tensor-reverse in the Morita convention, Rep(H) is categorically Morita equivalent to
-- Rep(H*). With the lineator s_X(v ⊗ x) = v₋₁x ⊗ v₀, the left action of λ ∈ H*
-- on V is λ(S⁻¹(v₋₁))v₀. The coproduct reversal is essential for compatibility with tensor.

-- Exercise 7.12.27 · p. 161. Verify the coaction and show that the correspondence of
-- 7.12.26 is tensor with target Rep(H*ᶜᵒᵖ), using the corrected H*-action above.

-- Proposition 7.12.28 · p. 161. The C-internal Hom [X,Y] acting on Z is canonically
-- isomorphic to the dual of [Z,X] over the dual category acting on Y. In the final
-- evaluation argument on this page both functors corepresent F ↦ Hom(Z,F(X)).
-- The comparison therefore uses no choice of an algebra presenting M.
#check DualModuleCategory.rankOneHomEquiv
#check DualModuleCategory.dualInternalHom
#check DualModuleCategory.rankOneIsoDual
#check DualModuleCategory.internalHomComparison
#check DualModuleCategory.exists_internalHomComparison

-- Remark 7.12.29 · p. 161. The comparison is a module isomorphism. Its compatibility
-- with the two lineators is precisely the square (7.39).
#check DualModuleCategory.rankOneIsoDual_comm

/-! ### §7.13. The center construction -/

-- Definition 7.13.1 · p. 162. A central object carries a half-braiding natural in X and
-- multiplicative on tensors. Mathlib stores Z ⊗ X ≅ X ⊗ Z; use its inverse for the book's γ_X.
#check Center
#check HalfBraiding
#check Center.Hom

-- Exercise 7.13.2 · p. 162. The associator is central. The unit crossing in the book’s
-- direction is l_X⁻¹ ∘ r_X : X ⊗ 1 → 1 ⊗ X. Dualize the inverse crossing to obtain duals.
section
variable (C : Type*) [Category* C] [MonoidalCategory C]
#synth MonoidalCategory (Center C)
end

-- Remark 7.13.3 · p. 162. The half-braiding on a central object supplies the center's braiding.
#check Center.braiding

-- Remark 7.13.4 · p. 163. The monoidal forgetful functor returns the underlying object.
#check Center.forget

-- Exercise 7.13.5 · p. 163. Invert the half-braiding to compare Z(C) with Z(Cᵒᵖ),
-- where op reverses tensor products. Check monoidality of the equivalence.

-- Exercise 7.13.6 · p. 163. Lift a pivotal structure from C to its center.

-- Exercise 7.13.7 · p. 163. Prove that the center of an indecomposable multitensor
-- category is abelian with scalar unit endomorphisms. See 7.13.8 for the finite case.

-- Proposition 7.13.8 · p. 163. The center identifies with endofunctors of C as
-- a regular C-bimodule, and is finite for every finite multitensor C.
-- The equivalence is linear and monoidal. Evaluating the right lineator of X ↦ X ⊗ Z
-- at the unit gives (7.44). The end applied to an injective cogenerator gives finiteness.
-- Lift the sandwich action to the entire monoidal Deligne product. Restriction to
-- pure pairs recovers the two commuting lineators and is a tensor equivalence.
#check actionRight_preservesFiniteLimits
#check InternalHochschild.deligneAction
#check InternalHochschild.deligneRegularEnvelopingAction
#check InternalHochschild.deligneLinearModule
#check InternalHochschild.RegularEnvelopingAction.dualCenterEquivalence
#check InternalHochschild.centerEquivalence
#check InternalHochschild.centerEquivalence_monoidal
#check InternalHochschild.centerEquivalence_linear
#check BimoduleFunctor.regularCenterEquivalence
#check BimoduleFunctor.regularCenter_monoidal
#check BimoduleFunctor.regularCenter_linear
#check BimoduleFunctor.regularCenter_crossing
#check BimoduleFunctor.regularCenter_tensorator
#check BimoduleFunctor.regular_exact
#check CentralEnd.exists_end
#check CentralEnd.finiteAdjunction
#check CentralEnd.finiteAbelian
#check CentralEnd.finiteMultitensor
#check CentralEnd.finiteTensor

-- Exercise 7.13.9 · p. 163. Check that the comparison in 7.13.8 intertwines composition
-- of bimodule endofunctors with tensor product coherently.
#check BimoduleFunctor.regularCenter_tensorator
#check BimoduleFunctor.regularCenter_monoidal

-- Remark 7.13.10 · p. 163. This endofunctor description corresponds to realizing the center of a
-- ring as its regular bimodule endomorphisms.

-- Corollary 7.13.11 · p. 163. For a finite tensor category the forgetful functor
-- is dominant. The cited 7.12.13 requires a simple unit. In fact over a split field
-- one obtains an epimorphism by extending a projective presentation at the unit.
-- The preceding multitensor hypothesis alone cannot suffice. All off-diagonal blocks
-- of these subquotients vanish, whereas Mat₂(Vec) has nonzero off-diagonal objects.
#check BimoduleFunctor.regularCenterForgetIso
#check BimoduleFunctor.dominant_forget_iff_evaluateUnit
#check SimpleProjectiveCovers.exists_natTrans_of_simple
#check CentralEnd.epi_evaluation_unit
#check CentralEnd.exists_central_epi
#check CentralEnd.epi_counit
#check CentralEnd.dominant_forget
#check CenterDiagonal.offDiagonal_isZero
#check CenterDiagonal.not_dominant

/-! ### §7.14. The quantum double construction for Hopf algebras -/

-- Definition 7.14.1 · p. 164. Reconstruct the quantum double from the composite
-- fiber functor Z(Rep H) → Rep H → Vec, using the Hopf structure of 5.3.1.
#check QuantumDouble.fiber
#check QuantumDouble.isFiberFunctor
#check QuantumDouble.reconstructed
#check QuantumDouble.hopf
#check QuantumDouble.finiteDimensional
#check QuantumDouble.antipode_bijective

-- Exercise 7.14.2 · p. 164. Convert half-braiding coherence to
-- (Δ ⊗ id)R_HZ = R_HZ¹³ R_HZ²³. Contracting the first leg gives the dual action on Z.
#check QuantumDouble.dualOperator_eq_gamma

-- Proposition 7.14.3 · p. 164. The canonical tensor corresponds to the identity
-- under convolution. Both antipode equations give its inverse. In (7.45) S⁻¹ on
-- the second leg is the inverse antipode of H*ᶜᵒᵖ, hence the transpose of S on H.
#check QuantumDouble.convEquiv
#check QuantumDouble.dualAntipode_laws
#check QuantumDouble.dualCopAntipode_laws
#check QuantumDouble.canonical
#check QuantumDouble.canonical_eq_sum
#check QuantumDouble.canonical_inv_left
#check QuantumDouble.canonical_inv_right

-- Exercise 7.14.4 · p. 164. Verify the two inverse identities of 7.14.3.
-- The subsequent Yang–Baxter identity R₁₂R₁₃R₂₃ = R₂₃R₁₃R₁₂ with Z in the middle
-- holds in H ⊗ Endₖ(Z) ⊗ H*ᶜᵒᵖ.
#check QuantumDouble.canonical_inv_left
#check QuantumDouble.canonical_inv_right

-- Definition 7.14.5 · p. 165. Take the algebra free product of H and H*ᶜᵒᵖ and
-- quotient by (7.46). The functional left after evaluating the two outer legs
-- of Δ²(f) sends x to f(h₃ x S⁻¹(h₁)).
#check QuantumDouble.translateDual_eq_sum
#check QuantumDouble.cross
#check OrderedPresentation.ideal
#check OrderedPresentation.homEquiv
#check QuantumDouble.Presented

-- Proposition 7.14.6 · p. 165. Central objects of Rep H are representations of
-- the presented double. Evaluating γ at the regular module gives the dual action.
-- Equivariance of the crossing gives (7.46). Ordered products identify the two
-- doubles, and restriction along this isomorphism gives the equivalence over Vec.
#check QuantumDouble.gamma_apply
#check QuantumDouble.dualOperator_eq_gamma
#check QuantumDouble.coaction_action
#check QuantumDouble.cross_relation_repr
#check QuantumDouble.presentationEquiv
#check QuantumDouble.comparison_obj_ρ
#check QuantumDouble.center_fiberEquivalent

-- Exercise 7.14.7 · p. 165. Reverse the order in (7.46) using S⁻¹. Derive
-- ∑ ⟨f₂,S⁻¹(h₂)⟩ f₁h₁ = ∑ ⟨f₁,S⁻¹(h₁)⟩ h₂f₂ and
-- hf = ∑ ⟨f₁,h₁⟩ ⟨f₃,S⁻¹(h₃)⟩ f₂h₂.

-- Proposition 7.14.8 · p. 165. (i) Ordered products span by (7.46). To prove
-- independence, evaluate the corresponding endomorphisms on the central induction
-- of the dual right regular module. The coefficient pairing is perfect. This gives
-- (7.47) and dim D(H) = (dim H)². (ii) The ideal of relations is the kernel of
-- the Hopf map on the free product. (iii) The quotient identifies with the
-- reconstructed Hopf algebra and the equivalence preserves tensor products.
#check OrderedPresentation.ordered_surjective
#check QuantumDouble.regularNatEquiv
#check QuantumDouble.testVector_bijective
#check QuantumDouble.ordered_bijective
#check QuantumDouble.ordered_mul
#check QuantumDouble.ofAlgebra_injective
#check QuantumDouble.ofDual_injective
#check QuantumDouble.multiplicationEquiv
#check QuantumDouble.multiplicationEquiv_tmul
#check QuantumDouble.finrank_presented
#check QuantumDouble.ker_freeAction
#check QuantumDouble.isHopfIdeal
#check QuantumDouble.presentedHopfAlgebra
#check QuantumDouble.projection_apply
#check QuantumDouble.antipode_ofAlgebra
#check QuantumDouble.antipode_ofDual
#check QuantumDouble.doubleEquiv
#check QuantumDouble.center_fiberEquivalent

-- Exercise 7.14.9 · p. 165. Prove the ordered basis, Hopf ideal and reconstruction
-- assertions of 7.14.8. The preceding checks give the three steps.

-- Remark 7.14.10 · p. 165. The dual factor has reversed coproduct. On a pair
-- x ⊗ y its two components evaluate to f(yx).
#check QuantumDouble.dualCopComul_apply
#check QuantumDouble.dualCopHopfAlgebra
#check QuantumDouble.comul_ofDualLinear

-- Exercise 7.14.11 · p. 166. For ℓ ≥ 3 odd and gxg⁻¹ = q²x in the Taft algebra,
-- prove twist equivalence of its double with u_q(sl₂) ⊗ k[ℤ/ℓℤ].

-- Remark 7.14.12 · p. 166. At the stated roots of unity, the Drinfeld double and the tensor
-- product of the small quantum group with the torus group algebra are twist equivalent.

-- Exercise 7.14.13 · p. 166. Present the double of the Nichols algebra of 5.5.8 by
-- generators and relations.

/-! ### §7.15. Yetter-Drinfeld modules -/

-- Exercise 7.15.1 · p. 166. Translate colinearity of the crossing to relation (7.48).
#check YetterDrinfeld.colinear_iff

-- Definition 7.15.2 · p. 166. A left action and left coaction satisfy (7.48),
-- τ(hz) = ∑ h₁ z₋₁ S(h₃) ⊗ h₂ z₀. Flipping the coaction identifies left comodules
-- with right comodules for the coopposite. The tensor action uses Δ, as corrected.
#check LeftCoaction.underlyingEquiv_leftCoact
#check YetterDrinfeld.Compatible
#check YetterDrinfeld.compatible_iff
#check YetterDrinfeldModule
#check YetterDrinfeldModule.Hom.comm
#check YetterDrinfeldModule.tensor_ρ_apply
#check YetterDrinfeldModule.tensor_leftCoact
#check YetterDrinfeldModule.unit_ρ_apply
#check YetterDrinfeldModule.unit_leftCoact

-- Proposition 7.15.3 · p. 166. The center of finite-dimensional left K-comodules
-- is tensor equivalent to finite-dimensional Yetter–Drinfeld modules. Only the
-- objects must be finite dimensional. Reconstruct the action from coefficients
-- as in §5.4, use (7.48) for colinearity and invert the crossing by the antipode.
#check leftComoduleTensorCategory
#check YetterDrinfeld.exists_coefficient
#check YetterDrinfeld.action_unique
#check YetterDrinfeld.colinear_iff
#check YetterDrinfeld.action_compatible
#check YetterDrinfeld.halfBraidingOfAction
#check YetterDrinfeld.action_lift
#check YetterDrinfeldModule.fromCenterFullyFaithful
#check YetterDrinfeldModule.equivalence
#check YetterDrinfeldModule.tensorCategory
#check YetterDrinfeldModule.tensorEquivalence

-- Exercise 7.15.4 · p. 166. Complete the equivalence in 7.15.3, tensoring K-modules
-- with k(z ⊗ w) = ∑ k₁z ⊗ k₂w.
#check YetterDrinfeldModule.tensor_ρ_apply

/-! ### §7.16. Invariants of categorical Morita equivalence -/

-- The faithful exact module category in this section is finite.

-- Theorem 7.16.1 · p. 166. The dual of C ⊠ C*_M at a finite faithful exact
-- module category M is canonically equivalent to Z(C). Extend (X,F) ↦ F(X ⊙ −)
-- along the Deligne functor. Restriction recovers the two commuting lineators.
-- Apply 7.12.11 to the simultaneous endofunctors and recover (7.49).
#check DualModuleCategory.PairEvaluation.pureMonoidal
#check DualModuleCategory.PairEvaluation.extension
#check DualModuleCategory.PairEvaluation.simultaneous
#check DualModuleCategory.PairEvaluation.linearModule
#check DualModuleCategory.SimultaneousAction.dualBimoduleEquivalence
#check DualModuleCategory.SimultaneousAction.dualCenterEquivalence
#check DualModuleCategory.deligneCenterEquivalence
#check DualModuleCategory.deligneCenterEquivalence_tensor
#check DualModuleCategory.simultaneousActionIsEquivalence
#check DualModuleCategory.bimoduleCenterEquivalence
#check DualModuleCategory.bimoduleCenterEquivalence_linear
#check DualModuleCategory.bimoduleCenterEquivalence_monoidal
#check DualModuleCategory.simultaneousLineator_translation

-- Corollary 7.16.2 · p. 167. The centers of C and its dual over M are tensor
-- equivalent. Both compare with the same simultaneous endofunctors. The comparison
-- reverses braiding in functional composition order, before passing to the opposite.
#check DualModuleCategory.dualCenterComparisonIsEquivalence
#check DualModuleCategory.centerEquivalenceOfFaithful
#check MoritaDualEquivalence.braidedCenterEquivalenceOfFaithful
#check AreCategoricallyMoritaEquivalent.equivalentCentersOfFiniteTensor

-- Remark 7.16.3 · p. 167. For M = Mod_C(A), the center equivalence sends Z to Z ⊗ A with left
-- action induced by moving A past Z by its half-braiding.

-- Remark 7.16.4 · p. 167. The equivalence of centers preserves braiding, as proved in 8.5.3.

-- Proposition 7.16.5 · p. 167. FI(𝟙) is the tensor image of *A and, for a
-- finite tensor category, FPdim(I(𝟙)) = FPdim(C). For (i) apply (7.38)
-- at the unit. The equivalence in 7.13.8 preserves evaluation there.
-- For (ii) test the induction end against projective covers and sum the
-- multiplicities. This argument works for arbitrary I(V).
#check InternalHochschild.RegularEnvelopingAction.exactAction
#check InternalHochschild.RegularEnvelopingAction.evaluationIso
#check InternalHochschild.RegularEnvelopingAction.inductionUnitIso
#check InternalHochschild.deligneInductionUnitIso
#check DualModuleCategory.reverseInternalHomComparison
#check CentralEnd.inductionUnitIso
#check SimpleProjectiveCovers.natTransEquiv
#check CentralEnd.finrank_hom_induction
#check CentralEnd.fpDim_induction
#check CentralEnd.fpDim_induction_unit

-- Theorem 7.16.6 · p. 168. FPdim(Z(C)) = FPdim(C)² for a finite tensor
-- category. Apply 6.2.4 to the dominant forgetful functor (7.13.11), then
-- use the dimension equality in 7.16.5(ii), as corrected.
#check CentralEnd.forget_isTensorFunctor
#check CentralEnd.fpDim_induction_unit_ratio
#check CentralEnd.globalFPDim_center

-- Corollary 7.16.7 · p. 168. An exact indecomposable module category and its
-- duality data give FPdim(C) = FPdim(C*_M). Compare the squares using 7.16.2
-- and 7.16.6, then use positivity. A simple object witnesses that M is nonzero.
#check IsIndecomposableModuleCategory.finiteAbelian_of_exact
#check DualModuleCategory.finiteTensorOfIndecomposable
#check FiniteTensorCategory.globalFPDim_equivalence
#check CentralEnd.globalFPDim_of_center_equivalence
#check DualModuleCategory.globalFPDim_of_exact

-- Exercise 7.16.8 · pp. 168–169. Normalize module dimensions d by ∑ᵢ d(Mᵢ)² = FPdim(C).
-- Prove that FPdim([M,N]) = d(M)d(N) characterizes this normalization. The checks give
-- existence and uniqueness of the normalized function and a dimension from a separator.
#check existsUnique_moduleFPDimension
#check internalHom_isModuleFPDimension

-- Exercise 7.16.9 · pp. 169–170. Write a = FPdim_C(A), c = FPdim(C).
-- (i–ii) Prove FPdim_C(X) = a FPdim_dual(X) for bimodules. If the dual is semisimple,
-- the squared ambient dimensions of its simples sum to a²c. For simple left modules
-- the sum is ac.
-- (iii–iv) Bound dim Hom(V ⊗ V*,A) below by a FPdim(V)²/c and specialize to module
-- algebras for semisimple quasi-Hopf algebras, including the invariant-space bound.
-- (v–viii) For semisimple Hopf actions deduce internal semisimplicity from ordinary
-- semisimplicity and apply the bounds. Test the converse in positive characteristic and
-- prove it assuming cosemisimplicity.
-- (ix) For the 16-dimensional Nichols algebra use the action on Mat₂(B) given by a pair
-- generating the matrix algebra B. The invariants are scalars, violating the bound when
-- dim(B) > 4.

/-! ### §7.17. Duality for tensor functors and Lagrange’s Theorem -/

-- The exact faithful D-module category M is finite.

-- Definition 7.17.1 · p. 170. For an exact faithful D-module category M, an
-- exact pair requires the restricted action along F to be exact as well.
#check RestrictAction.linearOfTensorFunctor
#check IsExactPair

-- Definition 7.17.2 · p. 171. F* restricts the lineator of a D-linear endofunctor
-- to objects in the image of F. The action on the underlying objects is unchanged.
#check dualTensorFunctor
#check dualTensorFunctor_isTensorFunctor
#check dualTensorFunctor_exactPair

-- Definition 7.17.3 · p. 171. A surjective pair has dominant tensor functor.
-- An injective pair has fully faithful tensor functor.
#check IsSurjectivePair
#check IsInjectivePair

-- Theorem 7.17.4 · p. 171. Dualization exchanges surjective and injective
-- exact pairs. We use the subquotient image of §6.3 directly. For a dominant F
-- the module square descends to all subquotients. For a full F the counit is
-- monic, so each rank-one generator embeds in a restricted module endofunctor.
-- This also works when the restricted module category decomposes.
#check IsTensorFunctor.mono_counit_of_full
#check DualModuleCategory.exists_epi_rankOne
#check dualTensorFunctor_full_of_dominant
#check dualTensorFunctor_dominant_of_mono_counit
#check dualTensorFunctor_dominant_of_full
#check IsSurjectivePair.dual
#check IsInjectivePair.dual

-- Proposition 7.17.5 · p. 171. In a finite indecomposable multitensor category the block Cᵢₖ
-- implements a Morita equivalence of Cᵢᵢ and Cₖₖ. Use the columns as exact modules. Evaluation at
-- the unit summand identifies the functors between them with right translations by Cᵢₖ.
#check IsIndecomposableMultitensorCategory
#check IsSerreTensorIdeal.exists_complement
#check BlockMorita.columnExact
#check BlockMorita.column_faithful
#check BlockMorita.blockEquivalence
#check BlockMorita.blockEquivalence_inverse_obj
#check BlockMorita.translationComposition
#check BlockMorita.diagonalEquivalenceMonoidal
#check BlockMorita.blockFiniteTensor
#check BlockMorita.blockDualEquivalence
#check BlockMorita.blockMoritaEquivalent

-- Theorem 7.17.6 · p. 171. For a tensor subcategory C of a finite tensor category D the index
-- FPdim(D)/FPdim(C) is an algebraic integer. Restriction from Z(D) to the relative center Z_C(D)
-- is dominant. The two dimensions are FPdim(D)² and FPdim(C) FPdim(D), so 6.2.2 applies.
#check IsTensorSubcategory.finiteTensorCategory
#check IsTensorSubcategory.isTensorFunctor_inclusion
#check RelativeCenter.rigidCategory
#check RelativeEnd.finiteAdjunction
#check RelativeEnd.inductionHomEquiv
#check RelativeEnd.exists_extension
#check RelativeEnd.epi_comparison
#check RelativeEnd.dominant_restrict
#check RelativeCenter.globalFPDim_eq
#check IsTensorSubcategory.index_isIntegral
#check categoricalLagrange
#check ClosedSimpleClasses.fpIndex_isIntegral

-- Remark 7.17.7 · p. 172. For graded vector spaces this is Lagrange's theorem for subgroups of
-- finite groups.

/-! ### §7.18. Hopf bimodules and the Fundamental Theorem -/

-- Definition 7.18.1 · p. 172. A Hopf bimodule is a right module for A = [1,1] in C ⊠ Cᵒᵖ.
-- We use E for the acting category, J for ⊠ and h for the representing objects [1,V].
#check HopfBimodule.internalHom
#check HopfBimodule.Modules

-- Remark 7.18.2 · p. 172. Following the erratum, use left-exact endofunctors. On Hopf
-- bimodules Γ(M)(Y) represents X ↦ Hom(X ⊠ ᘁY, M). The regular module gives the identity
-- and the product gives composition Γ(M) ∘ Γ(N).
#check HopfBimodule.kernel_leftExact
#check HopfBimodule.kernelHom
#check HopfBimodule.kernelHom_natural_left
#check HopfBimodule.kernelHom_natural_right
#check HopfBimodule.kernelRegular
#check HopfBimodule.kernelProduct

-- Example 7.18.3 · p. 172. In Rep(H) the regular canonical algebra is H* with (x ⊗ y)φ evaluated at
-- a as φ(S⁻¹(y)ax).
-- In βM use am = (a ⊗ 1)m and mb = (1 ⊗ S(b))m. On pure tensors (7.54) is the
-- left exact extension in both arguments of
-- (V ⊠ W) ⊙ (X ⊠ Y) = (V ⊠ Y) ⊗ₖ Hom(W*,X).

-- Exercise 7.18.4 · p. 173. Identify A with H* with convolution. In the corrected
-- bimodule conventions right A-modules correspond to left H-coactions on βM satisfying
-- τ(am) = ∑ m₋₁ S(a₂) ⊗ a₁m₀ and τ(mb) = ∑ S⁻¹(b₂)m₋₁ ⊗ m₀b₁.
-- Prove β(M ⊙ N) ≅ ((βN)ᵈ ⊗_H (βM)ᵈ)ᵈ where (aλb)(m) = λ(bma).

-- Proposition 7.18.5 · p. 173. For any exact action with (X ⊠ Y) ⊙ 1 ≅ X ⊗ Y naturally,
-- both free modules (V ⊠ 1) ⊗ A and (1 ⊠ V) ⊗ A identify with [1,V]. By 7.10.1 these
-- functors are equivalences. Both give V ⊗ − on kernels, and ρ is monoidal by (7.56).
#check HopfBimodule.freeOrbitIso
#check HopfBimodule.freeLeftIso
#check HopfBimodule.freeRightIso
#check HopfBimodule.comparisonEquivalence
#check HopfBimodule.finiteTensorCategory
#check HopfBimodule.freeEquivalences
#check HopfBimodule.leftKernel
#check HopfBimodule.rightKernel
#check HopfBimodule.leftMonoidal
#check HopfBimodule.rightMonoidal
#check HopfBimodule.ρ
#check HopfBimodule.ρ_isMonoidal

-- Remark 7.18.6 · p. 173. The alternative diagram (7.57) expresses the same compatibility.

-- Equations (7.58)–(7.59). Transpose the left regular action and pull the resulting right
-- module back along the equivalence. The right action in (7.58) ends with id_{M*} ⊗ ev_A,
-- an evaluation. Its preimage D has dimension one by cancellation.
#check RightModules.dualOfLeft
#check RightModules.dualRegular
#check HopfBimodule.dualObjectIso
#check HopfBimodule.isoOfDualRegular
#check HopfBimodule.dualObject_invertible
#check HopfBimodule.dualObjectIso_unique

-- Theorem 7.18.7 · p. 174. The object of (7.59) is dual to the distinguished object Xρ.
-- Compare the simple top and socle of a product of projectives. The linear Deligne
-- universal property gives the exterior Hom formula and projectivity used in this comparison.
#check DeligneTensorProduct.homEquiv
#check DeligneTensorProduct.projective
#check HopfBimodule.scalar_top_socle_exterior
#check HopfBimodule.deligne_iso_dual_of_distinguished
#check HopfBimodule.dualObject_iso_of_product

-- Lemma 7.18.8 · p. 174. For any projective P, (P ⊠ 1) ⊗ A is injective. The internal
-- Hom functor into the regular module category preserves projectives, which are injective.
#check HopfBimodule.projective_internalHom
#check HopfBimodule.freeLeftUnderlyingIso
#check HopfBimodule.injective_freeLeft

-- Proposition 7.18.9 · p. 175. A map A → A** of nonzero left trace forces semisimplicity.
-- Split the unit off A ⊗ A* as in the errata. The Deligne property supplies the exterior
-- Hom formula and preservation of epimorphisms used to detect projectivity of the unit.
#check HopfBimodule.projective_of_tensor_of_trace
#check HopfBimodule.projective_of_exterior
#check HopfBimodule.deligne_semisimple_of_trace

-- Corollary 7.18.10 · p. 175. For finite-dimensional H, nonzero trace of S² forces
-- semisimplicity and cosemisimplicity. Exercise 7.10.10 gives both directions by Maschke.
#check IntegralPairing.semisimple_iff_trace_antipode_sq_ne_zero
#check IntegralPairing.larson_radford

-- Example 7.18.11 · p. 175. When C = Rep(H), the canonical algebra, its dual, and the integral
-- identify D with the inverse distinguished character.

-- Proposition 7.18.12 · p. 175. Take λ in H* as in the erratum. For every coproduct expansion
-- λ(y S²(x)) = ∑ α(x₂)λ(x₁y), equivalently λ(xy) = ∑ λ(y S²(x₁))α⁻¹(x₂).
#check IntegralPairing.distinguishedCharacter
#check IntegralPairing.integral_switch
#check IntegralPairing.contraction_bijective
#check IntegralPairing.nakayama
#check IntegralPairing.nakayama_inverse

-- Remark 7.18.13 · p. 175. The Nakayama automorphism x ↦ ∑ S²(x₁)α⁻¹(x₂) reduces to S²
-- for a unimodular Hopf algebra.
#check IntegralPairing.nakayama_of_coincident

-- Proposition 7.18.14 · p. 176. When H* is unimodular, the coproduct of any left integral
-- I of H satisfies Δ(I) = ∑ S²(I₂) ⊗ I₁. Apply 7.18.12 to the ordinary dual Hopf algebra.
#check QuantumDouble.dualHopfAlgebra
#check QuantumDouble.bidual_leftIntegral
#check QuantumDouble.comul_leftIntegral
#check QuantumDouble.comul_leftIntegral_repr

-- Proposition 7.18.15 · p. 176. The double of a finite-dimensional semisimple and
-- cosemisimple Hopf algebra is semisimple in every characteristic. The cross relation
-- and 7.18.14 turn the ordered product of normalized integrals into a normalized integral.
#check QuantumDouble.leftIntegral_product
#check QuantumDouble.counit_integral_product
#check QuantumDouble.isSemisimpleRing_reconstructed
#check QuantumDouble.isSemisimpleRing_presented
#check QuantumDouble.isSemisimpleRing_double

-- Remark 7.18.16 · p. 176. The alternative argument factors the trace of S² on the double into its
-- traces on H and its dual factor.

/-! ### §7.19. Radford’s isomorphism for the fourth dual -/

-- Theorem 7.19.1 · p. 177. The two double duals differ by conjugation. The outer
-- factors of (7.64) are Xρ* and Xρ, since D here in EGNO denotes the dual of Xρ.
-- The two transpositions of the projective Hom pairing give the comparison on every
-- object. Their compatibility with tensor products gives the tensor equation.
#check Radford.pairing
#check Radford.Pairing.component_natural
#check Radford.Pairing.component_tensor
#check Radford.isomorphism
#check Radford.isomorphism_tensor
#check Radford.isomorphismMonoidal
#check Radford.isomorphism_unit

-- Corollary 7.19.2 · p. 177. A common positive power of the two double-dual functors
-- is naturally tensor isomorphic. Iterate (7.64) and cancel the conjugating object
-- when its power reaches the tensor unit. Finiteness of the simple classes suffices.
#check IsTensorInvertible.exists_tensorPower_iso_unit
#check Radford.Crossing.iterate
#check Radford.exists_power_iso
#check Radford.exists_power_monoidal

-- Corollary 7.19.3 · p. 177. For a fusion category the identity and fourth dual are
-- canonically monoidally isomorphic. The unimodular specialization also compares the
-- two double duals. The separate fourth-dual construction verifies choice independence.
#check Radford.unimodularIso
#check Radford.unimodularIso_tensor
#check Radford.unimodularIsoMonoidal
#check FusionCenter.canonicalFourthDual
#check FusionCenter.canonicalFourthDual_tensor
#check FusionCenter.canonicalFourthDual_unit
#check FusionCenter.canonicalFourthDual_eq_square

-- Remark 7.19.4 · p. 177. The square of a pivotal structure and the canonical fourth-dual
-- identification differ by a monoidal automorphism of the identity.

-- Example 7.19.5 · p. 177. For comodules over the small quantum group of sl₂, V and V** need not
-- even be isomorphic as objects.

/-! ### §7.20. The canonical Frobenius algebra of a unimodular category -/

-- Proposition 7.20.1 · p. 178. For a right-module isomorphism A* ≅ A, transport the dual
-- of multiplication and the dual of the unit by (7.67) and (7.68). The two triangle
-- identities give a counital coalgebra and its coproduct satisfies both bimodule equations.
#check FrobeniusPairing.ofRegularIso
#check FrobeniusPairing.ofRegularIso_comul
#check FrobeniusPairing.ofRegularIso_counit
#check FrobeniusPairing.isFrobenius_ofRegularIso

-- Exercise 7.20.2 · p. 178. Verify the Frobenius identities in 7.20.1.
#check FrobeniusPairing.isFrobenius_ofRegularIso

-- Definition 7.20.3 · p. 178. The coproduct of a Frobenius algebra object intertwines
-- multiplication on both sides.
#check IsFrobeniusAlgebraObject

-- Corollary 7.20.4 · p. 178. The canonical algebra of a unimodular multitensor category
-- is Frobenius. Duality at the unit extends to the enveloping category from an exterior
-- projective generator. Restricted Yoneda gives (7.66). Apply Proposition 7.20.1.
-- For a simple unit this formulation of unimodularity agrees with Definition 6.5.7.
#check isUnimodularMultitensorCategory_iff
#check DeligneTensorProduct.isUnimodular
#check HopfBimodule.envelopingExactAction
#check HopfBimodule.unimodularRegularIso
#check HopfBimodule.canonical_isFrobenius_of_product
#check HopfBimodule.envelopingAlgebra_frobenius

-- Remark 7.20.5 · p. 178. The Frobenius structure can depend on φ even up to isomorphism. In a
-- tensor category, multiplying φ by t ∈ kˣ scales the coproduct by t and the counit by t⁻¹.
-- More generally, for φ′ = Tφ with T an A-module automorphism one has
-- Δ′ = (T ⊗ T) Δ T⁻¹ and ε′ = ε T⁻¹. The checks cover the scalar case.
#check CanonicalAlgebra.change_of_form
#check CanonicalAlgebra.change_comul_counit

-- Example 7.20.6 · p. 179. For unimodular H, the integral supplies a second coproduct on the
-- algebra H* giving the canonical Frobenius structure.

-- Exercise 7.20.7 · p. 179. Prove that the second coproduct on H* is H ⊗ Hᶜᵒᵖ-linear
-- and an H*-bimodule map. Determine its counit.

/-! ### §7.21. Categorical dimension of a multifusion category -/

-- Remark 7.21.1 · p. 179. Each simple object's squared norm is nonzero.
#check BlockMorita.blockNorm_ne_zero

-- Definition 7.21.2 · p. 179. For a simple X, an isomorphism φ : X ≅ X** gives |X|² as the product
-- of the left traces of φ and (φ⁻¹)*. The scalar construction for a tensor category takes φ as an
-- argument. For a simple object the result is independent of that choice.
#check squaredNormOfIso
#check FusionCenter.squaredNormOfIso_independent

-- Definition 7.21.3 · p. 179. Sum |X|² over all simple classes to obtain the categorical dimension
-- of a fusion category, using chosen isomorphisms to double duals. For a multifusion category the
-- book also defines the dimension of each block Cᵢⱼ by restricting this sum.
#check categoricalDimOfIso

-- Example 7.21.4 · p. 179. On each simple matrix block the square of the antipode
-- acts by conjugation. Its trace is the squared norm of that simple representation.
-- Summing gives the categorical dimension in any characteristic.
#check FiniteModuleRep.simpleBlocks
#check IntegralPairing.trace_antipode_sq_eq_categoricalDim

-- In §§7.21.5–8 the category C is fusion.

-- Lemma 7.21.5 · p. 180. The canonical algebra comparison acts diagonally. On each
-- simple summand, the product of the two left traces in EGNO's convention is its
-- squared norm. The trace condition uniquely determines the fourth-dual component.
#check CanonicalAlgebra.exteriorDecomposition
#check CanonicalAlgebra.fusionComparison_unique
#check CanonicalAlgebra.prefixTrace_eval
#check CanonicalAlgebra.fusion_prefix_iff
#check CanonicalAlgebra.fusion_prefix_eq_iff

-- Corollary 7.21.6 · p. 180. For a fusion category the left trace of the canonical
-- comparison is dim(C). Add the squared norms from the diagonal components in 7.21.5.
#check CanonicalAlgebra.trace_eq_sum
#check CanonicalAlgebra.fusion_dimension

-- Theorem 7.21.7 · p. 180. The comparison δ_X of double duals is characterized on simples by
-- Trᴸ(φ⁻¹) Trᴸ(φ ∘ δ_X⁻¹) = |X|², with φ as on p. 180. Write F for the double dual. The Lean
-- theorem takes the inverse of the book’s φ as its input. The second trace then uses g_X followed
-- by F(φ). This identity determines g_X uniquely.
#check FusionCenter.canonicalFourthDual_trace_product
#check FusionCenter.canonicalFourthDual_app_iff

-- Corollary 7.21.8 · p. 180. In a fusion category, for φ : V → **V the left trace of φ* is the
-- left trace of δᵥ⁻¹ ∘ φ. In fourth-dual coordinates take V = F(X) and f from F(X) to X. The
-- corrected composite applies f first, then g_X. Cyclicity gives the equivalent formula with F(f).
#check FusionCenter.canonicalFourthDual_trace
#check FusionCenter.canonicalFourthDual_trace_mate

-- Definition 7.21.9 · p. 181. A lift consists of X and f : X → X** with f**
-- ∘ f = gₓ. In the fusion case g is canonical. For multifusion categories in characteristic zero
-- the construction uses a chosen compatible g. Semisimplicity of the order-two equivariantization
-- requires characteristic other than two.
#check NormalizedLift
#check SphericalCover
#check FusionCenter.CanonicalCover.Cover

-- Corollary 7.21.10 · p. 181. The pivotalization of a fusion category formed with the canonical
-- fourth-dual identification carries a spherical structure. The monoidal category of normalized
-- lifts has inverse-transpose duals and a tautological pivot. Its dimensions agree on dual objects
-- over every algebraically closed field. This argument does not require the cover to be
-- semisimple.
#check FusionCenter.canonicalFourthDual_lift_balanced
#check FusionCenter.canonicalFourthDual_dual
#check FusionCenter.CanonicalCover.monoidal
#check FusionCenter.CanonicalCover.rigid
#check FusionCenter.CanonicalCover.pivotal
#check FusionCenter.CanonicalCover.pivotal_isSpherical

-- Remark 7.21.11 · p. 181. The characteristic-zero multifusion pivotalization doubles categorical
-- dimension. For a fusion category, pivotalization also doubles Frobenius–Perron dimension.
-- The checks here are the group-order formulas for a fusion category with an action.
#check EquivariantObject.globalCategoricalDim
#check EquivariantObject.globalFPDim

-- Theorem 7.21.12 · p. 181. Every block of an indecomposable multifusion category
-- over an algebraically closed field of characteristic zero has nonzero dimension.
-- The two traces defining a squared norm can lie on different simple unit summands.
-- The Gram matrix proves total positivity for every simple in the block. Summing
-- gives positivity over ℂ and the strict dimension bound for a nontrivial fusion category.
#check BlockMorita.blockNormOfIso_independent
#check BlockMorita.blockNorm_totallyPositive
#check BlockMorita.blockDimension_ne_zero_of_indecomposable
#check BlockMorita.blockNorm_positive
#check BlockMorita.blockDimension_positive
#check FusionCenter.categoricalDimOfIso_one_le

-- For a chosen pivot, each object dimension and each idempotent trace is an algebraic integer.
#check FusionCenter.pivotalDimension_isIntegral
#check FusionCenter.pivotalTrace_idempotent_isIntegral

-- Definition 7.21.13 · p. 181. A totally positive algebraic number has positive value under every
-- embedding into ℂ.
#check IsTotallyPositiveAlgebraic

-- Proposition 7.21.14 · p. 182. Every simple squared norm is a totally positive
-- algebraic integer. The integral Gram matrix works for off-diagonal blocks too.
-- For a fusion category, subtracting the unit contribution leaves a sum of
-- totally positive conjugates, so dim(C) − 1 is totally nonnegative.
#check BlockMorita.blockNorm_totallyPositive
#check FusionCenter.squaredNormOfIso_totallyPositive
#check FusionCenter.categoricalDimOfIso_sub_one_totallyNonnegative

-- Proposition 7.21.15 · p. 182. For a finite group acting on a fusion category in
-- characteristic zero, dim(Cᴳ) = |G| dim(C). Normalize the left trace on each simple,
-- lift the comparison to equivariant objects and apply induction–restriction reciprocity.
-- The same proof works whenever the group order is nonzero in the field.
#check EquivariantObject.liftNormalizedComparison
#check EquivariantObject.quantumDimension_forget
#check EquivariantObject.globalCategoricalDim

-- Proposition 7.21.16 · p. 182. For a fusion category the endomorphism ε m Δ e is
-- independent of the Frobenius comparison. Its rescaling multiplies Δ and ε by inverse
-- scalars, as in the corrected proof. Connectedness follows from simplicity of the unit.
#check CanonicalAlgebra.dimensionEnd
#check CanonicalAlgebra.change_of_form
#check CanonicalAlgebra.change_comul_counit
#check CanonicalAlgebra.internalEnd_dimension_independent

-- Definition 7.21.17 · p. 183. The composite in (7.75) belongs to End(1 ⊠ 1).
-- It need not be an automorphism.
#check CanonicalAlgebra.dimensionEnd

-- Proposition 7.21.18 · p. 183. In the fusion case the dimension endomorphism is
-- dim(C) times the identity of the enveloping unit. Identify the composite with the
-- trace of the canonical comparison and apply 7.21.6.
#check CanonicalAlgebra.dimensionEnd_eq_trace
#check CanonicalAlgebra.fusion_dimensionEnd

-- Corollary 7.21.19 · p. 183. In characteristic zero the canonical algebra of a
-- multifusion category admits a Frobenius structure for which multiplication after
-- comultiplication is invertible (authors’ correction). The column argument proves
-- projectivity of the bimodules even for disconnected multifusion categories.
-- Separability then gives the required choice of the Frobenius structure.
#check DualModuleCategory.endofunctors_semisimple_of_multifusion
#check CanonicalAlgebra.bimodule_projective
#check CanonicalAlgebra.enveloping_separable
#check CanonicalAlgebra.enveloping_normalized_frobenius

/-! ### §7.22. Davydov-Yetter cohomology and deformations of tensor categories -/

-- Definition 7.22.1 · p. 184. Davydov–Yetter cohomology relative to a tensor
-- functor F is the cohomology of endomorphisms of the iterated F-tensor functors with their
-- alternating differential.
-- For fusion source the multilinear complex allows relative-center coefficients. Choose
-- both coefficients to be the unit for the book's definition. For the identity functor
-- the internal Hochschild construction also supplies a finite multitensor version.
#check DavydovYetter.Multilinear.term
#check DavydovYetter.Multilinear.d_apply
#check DavydovYetter.Multilinear.complex
#check InternalHochschild.finiteTensorComplex

-- Exercise 7.22.2 · p. 184. (i) H⁰_F consists of target unit endomorphisms a with
-- a ⊗ id_{F(X)} = id_{F(X)} ⊗ a under the unitors. It is k for scalar unit endomorphisms.
-- (ii) Tensor derivations are the cocycles Z¹_F. In characteristic zero identify them with
-- Lie(Aut⊗(F)). (iii–iv) For additively trivial first-order deformations and obstructions
-- use H²_F,H³_F for F and H³,H⁴ for C. A vanishing obstruction space gives unobstructedness.
-- (v) Compute the complex and cohomology for n × n matrices of vector spaces.

-- Proposition 7.22.3 · p. 184. For the forgetful functor on finite-dimensional
-- comodules the cochains are the full duals of the tensor powers of H. The authors’
-- correction removes the invariance condition. Matrix entries identify the two
-- outer cofaces with the counit and the internal cofaces with adjacent products.
-- This gives Hochschild cohomology with trivial coefficients in every degree.
#check FiniteRightComodule.cochainsEquiv
#check FiniteRightComodule.Hochschild.d_matrix
#check FiniteRightComodule.Hochschild.eq_d_iff
#check FiniteRightComodule.Hochschild.comparisonIso
#check FiniteRightComodule.Hochschild.cohomologyEquiv

-- Exercise 7.22.4 · p. 184. Verify the corrected Hochschild description in 7.22.3.
#check FiniteRightComodule.Hochschild.comparisonIso

-- Example 7.22.5 · p. 184. Davydov–Yetter cohomology of Vec_G is group cohomology Hⁿ(G,k).

-- Example 7.22.6 · p. 184. For a reductive algebraic group in characteristic zero the cohomology of
-- Rep(G) is (Λⁿ Lie G)^G.

-- Equation (7.79) · p. 185. For f : A^⊗n → A, the two outside terms multiply by A
-- on the left and right. The i-th inside term merges factors i and i+1 before applying f.
-- The signs start with +, alternate, and end with (−1)ⁿ⁺¹.
#check InternalHochschild.differential
#check InternalHochschild.differential_eq
#check InternalHochschild.differential_sq

-- Proposition 7.22.7 · p. 185. For the canonical algebra of the regular enveloping
-- action, the Hochschild complex is isomorphic to the Davydov–Yetter complex of the
-- identity tensor functor. The differential on tensor-functor cochains is the alternating
-- sum of their categorical faces. The n-fold product corresponds to the identity.
#check InternalHochschild.tensorFunctorEquiv_multiplyWord
#check InternalHochschild.tensorFunctorEquiv_differential
#check InternalHochschild.tensorComparisonIso
#check InternalHochschild.finiteEnvelopingComparisonIso
#check InternalHochschild.tensorCohomologyEquiv

-- Example 7.22.8 · p. 185. In the fusion case A⁽ⁿ⁾ decomposes as a sum indexed by n-tuples of
-- simples, with the last n factors given by the duals in reverse order.

/-! ### §7.23. Weak Hopf algebras -/

-- Definition 7.23.1 · p. 186. A weak Hopf algebra has multiplicative
-- coproduct, weak unit and counit identities, and an antipode satisfying the two counital
-- identities and the weak convolution-inverse identity (7.83–7.88).
#check IsWeakBialgebra
#check IsWeakAntipode
#check IsWeakHopfAlgebra
#check WeakBialgebra.target
#check WeakBialgebra.source

-- Exercise 7.23.2 · p. 187. In finite dimension prove bijectivity of S and construct the
-- dual weak Hopf algebra by transposing the structure maps. The checks prove (ii):
-- unital coproduct and multiplicative counit are equivalent and on a nonzero algebra
-- either gives an ordinary Hopf algebra.
#check IsWeakBialgebra.comul_one_iff_counit_mul
#check IsWeakBialgebra.counit_one_of_comul_one
#check IsWeakHopfAlgebra.ofHopfAlgebra
#check IsWeakHopfAlgebra.toHopfAlgebra

-- Exercise 7.23.3 · p. 187. Prove separability of the target and source bases
-- Aₜ = εₜ(A), Aₛ = εₛ(A).

-- Exercise 7.23.4 · p. 187. Show that these bases commute and S interchanges them.
-- Identify them with the right and left legs of Δ(1), characterized respectively by
-- Δ(h) = Δ(1)(h ⊗ 1) and Δ(h) = (1 ⊗ h)Δ(1).

-- Exercise 7.23.5 · p. 187. Establish rigidity and monoidality on Rep(A), with tensor
-- V ⊗_{Aₜ} W and unit Aₜ acted on by h · z = εₜ(hz). These checks give the action via
-- Δ on the image of Δ(1). The constraints below in 7.23.11 concern reconstructed A.
#check WeakBialgebra.tensorSpace
#check IsWeakBialgebra.tensor
#check IsWeakBialgebra.tensor_ρ
#check IsWeakBialgebra.tensorMap

-- Exercise 7.23.6 · p. 187. The unit is simple exactly when Z(A) ∩ Aₜ = k.
-- This condition defines connectedness. Coconnected means that A* is connected, and
-- biconnected requires both conditions. A nontrivial idempotent in Aₜ ∩ Aₛ ∩ Z(A)
-- splits the weak Hopf algebra into two summands.

-- Exercise 7.23.7 · p. 188. Indecomposability of A is equivalent to that of Rep(A).
-- Connectedness of A is equivalent to Rep(A) being tensor. The two bases generate the
-- minimal weak Hopf subalgebra Aₘᵢₙ, which is scalar precisely for ordinary Hopf algebras.

-- Exercise 7.23.8 · p. 188. Classify minimal weak Hopf algebras and prove that S² acts
-- on Aₘᵢₙ by an inner automorphism. Regularity means this restriction is the identity.

-- Exercise 7.23.9 · p. 188. Interpret regularity as the canonical bidual comparison
-- on the unit Aₜ being the identity.

-- Remark 7.23.10 · p. 188. Every weak Hopf algebra arises by twisting a regular one with the same
-- multiplication.

-- Proposition 7.23.11 · p. 188. The algebra Endₖ(F) reconstructs C as
-- representations of a weak Hopf algebra with base R (Szlachányi). Present
-- the tensor functor to R-bimodules by its balanced tensor products. Split these
-- using a nondegenerate separability idempotent as in 7.23.12. Weighted
-- matrix traces work even when a block size vanishes in k. Duality gives
-- the weak antipode. The comparison identifies the unit with the target
-- base and the tensor product with the image of Δ(1), including constraints.
#check BimoduleTensor
#check FrobeniusSystem.exists_of_semisimple
#check BimoduleTensor.split_μ
#check BimoduleTensor.isSeparableFrobenius
#check FiberEnd.Weak.coalgebra
#check FiberEnd.Weak.isWeakBialgebra
#check FiberEnd.Weak.isWeakAntipode
#check BimoduleTensor.baseEquiv
#check BimoduleTensor.target_range
#check BimoduleTensor.unit_action
#check FiberEnd.Weak.comparisonMonoidal
#check FiberEnd.Weak.merge_action_split
#check FiberEnd.Weak.tensorIso
#check FiberEnd.Weak.tensorIso_natural
#check FiberEnd.Weak.split_associator
#check FiberEnd.Weak.split_leftUnitor
#check FiberEnd.Weak.split_rightUnitor
#check BimoduleTensor.reconstruction

-- Exercise 7.23.12 · p. 188. Prove 7.23.11 by splitting the balanced tensor map.
-- Choose a nondegenerate separability tensor e so that f ↦ (f ⊗ id)e is an isomorphism
-- R* ≅ R. A Frobenius system supplies the two inverse contractions.
#check FrobeniusSystem.exists_of_semisimple
#check BimoduleTensor.split_μ

-- Exercise 7.23.13 · p. 188. For Vec with F(V) = V ⊗ R, describe Endₖ(F) and its dual
-- for all nondegenerate choices of the separability tensor.

-- Exercise 7.23.14 · p. 188. Show that symmetric Δ(1) yields regularity. Realize every
-- multifusion category by a regular weak Hopf algebra with commutative target base.

-- Exercise 7.23.15 · p. 189. Take M = R-mod, with the action from R-bimodules. Identify
-- the dual category with Rep(A*ᶜᵒᵖ) and interpret coconnectedness and biconnectedness.
-- The subsequent criterion for reconstruction is a faithful semisimple module category.

-- Exercise 7.23.16 · p. 189. In characteristic p put H = k[x,y,z]/(xᵖ,yᵖ,zᵖ) with primitive
-- generators. Use the truncated exponential of x ⊗ y ⊗ z as associator of a quasi-Hopf
-- algebra. Show it cannot be twisted to a Hopf algebra and deduce that its representation
-- category has no faithful semisimple module category.

-- Exercise 7.23.17 · p. 189. Construct a quasi-tensor functor to R-bimodules for every
-- finite tensor category using commutative semisimple R. Its endomorphism algebra motivates
-- the weak quasi-Hopf generalization.

/-! ### §7.24. Bibliographical notes -/

-- Sources for exact module categories, categorical Morita theory, reconstruction and dimensions.
-- The low-degree interpretation on p. 191 uses the correction to 7.22.2. Derivations
-- are 1-cocycles. First-order tensor-functor deformations and associator deformations
-- are governed by H²_F and H³ respectively, with obstructions one degree higher.

/-! ### §7.25. Other results -/

-- §7.25.1 · pp. 192–193. Classification of indecomposable exact module categories.
-- For finite G, the subgroup and multiplier description for Rep(G) works in positive
-- characteristic too. Fiber functors correspond to gauge classes of twists, or pairs
-- consisting of a subgroup and a nondegenerate multiplier up to the equivalence of 7.12.24.
#check FiniteGroupRepresentations.exists_projectiveRep_equivalence
#check FiniteGroupRepresentations.fiberPairClassification
#check FiniteGroupRepresentations.twistPairClassification

-- External classifications, statement only. The survey covers finite supergroups and
-- Taft algebras [EtO1], families of pointed and basic Hopf and quasi-Hopf algebras
-- [AndrM, Mom1, Mom2, GarM, GalM] and finite group schemes in positive characteristic [Gel2].
--
-- A classical fiber functor preserves vector-space dimensions. This holds automatically
-- for finite groups. For affine algebraic G the classical functors correspond to twists
-- in O(G × G)*. The cited cases are SL₃ [Oh1, Oh2], unipotent groups [EtG9] and nilpotent
-- groups [Gel3]. Nonclassical functors occur for SL₂. For Oq(SL₂)-comodules their coends
-- give quantum groups of nondegenerate bilinear forms [Bi, DuL].
--
-- In the graph description [EtO2, KirO, Os5], the two-dimensional representation acts
-- on the simple basis by the adjacency matrix AΓ. For a tree Γ, categorification exists
-- precisely when AΓ has eigenvalue −q−q⁻¹ with an eigenvector whose entries are all
-- nonzero (corrected p. 192). The ADE diagrams with spectrum in (−2,2) occur at roots
-- of unity, including the Verlinde cases. The general tree criterion remains external.

-- For complex SU(2) at level k ≥ 1, the spin-½ graphs of nonzero indecomposable finite
-- semisimple module categories are exactly the ADE diagrams of Coxeter number k+2.
-- At fixed level the number of vertices determines the module equivalence class.
-- Connected étale algebras give the A, even D, E₆ and E₈ cases.
#check SlTwo.SU2.module_realization_iff
#check SlTwo.SU2.module_equiv_iff_graph_iso
#check SlTwo.SU2.moduleClassesEquiv
#check SlTwo.SU2.moduleClassOf_eq_iff
#check SlTwo.SU2.extensionClassesEquiv
#check SlTwo.SU2.mem_range_extensionToModuleClass

-- §7.25.2 · p. 193. Subfactors. These are external results, statement only. A subfactor
-- N ⊂ M includes one von Neumann factor in another. Jones’s index theorem [Jon1] gives
-- exactly {4 cos²(π/n) | n ≥ 3} ∪ [4,∞), including realization of every listed value.
-- The invariants discussed include paragroups, λ-lattices and planar algebras. Weak Hopf
-- algebras describe finite depth examples [NikV2, NikV3].
--
-- The N-bimodule M generates a semisimple tensor category C for finite index. Its
-- simples occur in tensor powers over N. Finite depth means C is fusion. The N-M
-- bimodules generated by X = M give a C-module category with chosen simple X.
-- The converse construction from this categorical data uses a λ-lattice or planar
-- algebra to produce a subfactor of a hyperfinite II₁ factor. The index is
-- FPdim([X,X]) for the internal endomorphism object [X1, Gh, Wen2].
--
-- The final survey lists the exotic subfactor constructions [AsH, BiMPS, I1], the
-- classification up to index five [JMS], partial results on module categories for quantum
-- SU(N) [Oc3], and examples without a form over the cyclotomic integers [MorS].

end Chapter07

end books.Etingof_Tensor_Categories
