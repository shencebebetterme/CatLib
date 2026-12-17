/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 19:14:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SkeletalNormalization
public import CatLib.CategoryTheory.Linear.EilenbergWatts
public import CatLib.CategoryTheory.Abelian.FiniteWattsMonoidal
public import CatLib.CategoryTheory.Monoidal.SkeletalCocycleClassification
public import CatLib.CategoryTheory.Monoidal.CategoricalGroupClassification
public import CatLib.CategoryTheory.Monoidal.MonoidalStrictification
public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness
public import CatLib.CategoryTheory.Monoidal.UnitUniqueness
public import CatLib.TensorCategory.Equivariantization
public import CatLib.Models.GradedVec.Categories
public import CatLib.Models.GradedVec.Twist
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
import CatLib.TensorCategory.Tannaka.Uniqueness
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RepresentationTheory.Rep.Basic

namespace books.Etingof_Tensor_Categories

open CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ## Chapter 2. Monoidal categories -/
section Chapter02
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ### §2.1. Definition of a monoidal category -/

-- Definition 2.1.1 · p. 21. The tensor bifunctor has an associator satisfying the pentagon. Mathlib
-- packages the unit using the equivalent unitor presentation of 2.2.8.
#check MonoidalCategory
#check MonoidalCategory.pentagon

-- Definition 2.1.2 · p. 22. The unit is an object together with coherent multiplication 𝟙 ⊗ 𝟙 ≅ 𝟙. Mathlib
-- recovers that isomorphism from either unitor.
#check MonoidalCategoryStruct.tensorUnit

-- Remark 2.1.3 · p. 22. See 2.2.8 for the unitor formulation. Tensor product induces
-- an associative unital multiplication on isomorphism classes of objects.

-- Definition 2.1.4 · p. 22. A full monoidal subcategory is specified by an object predicate containing the
-- unit and closed under tensor.
#check ObjectProperty.IsMonoidal

-- Definition 2.1.5 · p. 22. EGNO's monoidal opposite reverses the order of tensor factors.
#check MonoidalOpposite

-- Remark 2.1.6 · p. 22. The ordinary dual category reverses arrows. It also inherits a monoidal structure.
#check Opposite

/-! ### §2.2. Basic properties of unit objects -/

-- Definition 2.2.1 · p. 23. The left and right unit constraints identify 𝟙 ⊗ X and X ⊗ 𝟙 with X.
#check MonoidalCategoryStruct.leftUnitor
#check MonoidalCategoryStruct.rightUnitor

-- Proposition 2.2.2 · p. 23. Removing one of two adjacent units gives the same morphism whichever
-- one is removed, on either side of X. Each identity follows by cancelling the last unitor from
-- its naturality square.
#check leftUnitor_unit_tensor
#check rightUnitor_tensor_unit

-- Proposition 2.2.3 · p. 23. The triangle axiom compares the associator with left and right unitors.
#check MonoidalCategory.triangle

-- Proposition 2.2.4 · p. 24. Both exterior unitor-associator diagrams commute. These formulas give the two
-- orientations on tensor products.
#check MonoidalCategory.leftUnitor_tensor_hom
#check MonoidalCategory.rightUnitor_tensor_hom

-- Corollary 2.2.5 · p. 24. The two unitors at the tensor unit coincide.
#check MonoidalCategory.unitors_equal

-- Proposition 2.2.6 · p. 25. Two unit objects have a unique isomorphism that preserves
-- their unit multiplications. Full faithfulness of left tensoring suffices.
#check existsUnique_unitIso

-- Exercise 2.2.7 · p. 25. Check that the canonical comparison of two units in Proposition 2.2.6
-- intertwines their multiplications ι and ι′.
#check existsUnique_unitIso

-- Definition 2.2.8 · p. 25. The unitor presentation used by Mathlib imposes the pentagon and triangle
-- axioms.
#check MonoidalCategory

-- Remark 2.2.9 · p. 25. Once the associative tensor product is fixed, units, when they exist, are unique
-- up to unique compatible isomorphism.
#check existsUnique_unitIso

-- Proposition 2.2.10 · p. 26. Endomorphisms of the tensor unit commute, and their tensor product
-- identifies under the unitor with their composite.
#check tensorUnit_comp_comm
#check tensorUnit_tensorHom

/-! ### §2.3. First examples of monoidal categories -/

-- Example 2.3.1 · p. 26. Cartesian products and the one-element set equip sets with their monoidal
-- structure.
#synth MonoidalCategory (Type)

-- Example 2.3.2 · p. 26. In an additive category the binary coproduct is a biproduct. The finite-coproduct
-- construction makes direct sum the tensor and zero the unit.
#check monoidalOfHasFiniteCoproducts

-- Example 2.3.3 · p. 26. Tensor products over a field give the monoidal structures on vector spaces and
-- finite-dimensional vector spaces.
#synth MonoidalCategory (FGModuleCat ℚ)

-- Example 2.3.4 · p. 26. The diagonal action on a tensor product equips the representation category with a
-- monoidal structure.
#synth MonoidalCategory (Rep ℚ (Multiplicative ℤ))

-- Example 2.3.5 · p. 27. Algebraic representations of an affine group tensor using its diagonal. Lie
-- algebra representations act on a tensor product by x⊗id + id⊗x.

-- Example 2.3.6 · p. 27. Multiplication in a monoid gives the tensor law on objects labelled by its
-- elements. With trivial automorphism group the discrete category realizes this example.
#synth MonoidalCategory (Discrete (Multiplicative ℤ))

-- In the linear version (2.17), degree t of V ⊗ W is the direct sum of Vₐ ⊗ Wᵦ over a * b = t.
-- Thus the degree-g and degree-h lines tensor to the degree-(g * h) line, with unit δ₁.
#check GradedVec.convolutionι
#check GradedVec.convolution_ext
#check GradedVec.monoidal
#check GradedVec.lineTensorIso
#check GradedVec.lineUnitIso

-- Exercise 2.3.7 · p. 27. A G-action on an abelian group A gives the skeletal monoidal groupoid
-- with objects G, automorphisms A and tensor a ⊗ b = a · g(b) over (g,h). Take the trivial
-- associator in the model of §2.11.
#check CategoricalGroupModel.isCategoricalGroup

-- Example 2.3.8 · p. 28. The skeletal groupoid has one object per degree with automorphism
-- group A. The pentagon is the cocycle equation. Its linear counterpart uses A = kˣ.
#check IsAssociatorCocycle
#check SkeletalCocycle
#check SkeletalCocycle.monoidalCategory
#check TwistedGradedVec
#check GradedVec.twistAssociator

-- Exercise 2.3.9 · p. 28. On δ_g verify l = ω(1,1,g)⁻¹ and r = ω(g,1,1). The triangle gives
-- ω(g,1,h) = ω(g,1,1)ω(1,1,h). Thus trivial unitors correspond to normalization ω(g,1,h) = 1.
#check GradedVec.twistLeftUnitor_line
#check GradedVec.twistRightUnitor_line
#check IsAssociatorCocycle.unit_factorization
#check IsAssociatorCocycle.normalized_iff_unit_values
#check SkeletalCocycle.normalized_iff_unitors
#check GradedVec.normalized_iff_diagram_unitors
#check GradedVec.normalized_iff_unitors

-- Remark 2.3.10 · p. 28. Cohomologous associator cocycles yield equivalent monoidal categories as in
-- 2.6.1. The same conclusion holds for their linear graded versions.
#check SkeletalCocycle.equivalent_iff
#check TwistedGradedVec.equivalent_of_cohomologous

-- Remark 2.3.11 · p. 28. Group-valued gradings and invertible arrows lead to categorical groups in §2.11.

-- Example 2.3.12 · p. 28. Composition makes endofunctors monoidal, with identity functor as unit. Mathlib
-- provides the structure explicitly.
#check endofunctorMonoidalCategory

-- Example 2.3.13 · p. 29. Bimodules over a ring tensor over that ring with the regular bimodule as unit.
-- Mathlib constructs relative tensor products for internal bimodules.
#check Bimod.tensorBimod

-- Example 2.3.14 · p. 29. Tangles form a monoidal category under side-by-side juxtaposition, with
-- composition given by stacking.

-- Exercise 2.3.15 · p. 29. Prove that juxtaposition of tangles defines a bifunctor and supplies
-- the monoidal constraints. Its unit object is 0 (correction on p. 30).

/-! ### §2.4. Monoidal functors and their morphisms -/

-- Definition 2.4.1 · p. 30. A strong monoidal functor has invertible tensor comparison maps that obey the
-- associativity constraint.
#check Functor.Monoidal
#check Functor.Monoidal.μIso

-- Remark 2.4.2 · p. 30. A monoidal structure on the same underlying functor can exist in several
-- inequivalent ways. See §2.6 for the classification.
#check Functor.Monoidal

-- Proposition 2.4.3 · p. 31. The tensor comparison intertwines both unitors and the unit comparison.
#check Functor.LaxMonoidal.left_unitality
#check Functor.LaxMonoidal.right_unitality

-- Exercise 2.4.4 · p. 31. Prove the two unit compatibilities of Proposition 2.4.3. The identity in
-- (2.27) is the identity of F(X).
#check Functor.LaxMonoidal.left_unitality
#check Functor.LaxMonoidal.right_unitality

-- Definition 2.4.5 · p. 31. The traditional strong monoidal data include a unit isomorphism and tensor
-- isomorphisms satisfying three coherence laws.
#check Functor.CoreMonoidal

-- Remark 2.4.6 · p. 31. The unit comparison is the canonical identification of the unit in the target with
-- the image of the source unit.
#check Functor.Monoidal.εIso

-- Remark 2.4.7 · p. 31. Identity functors and composites of strong monoidal functors have strong monoidal
-- structures.
example {C D E : Type*} [Category* C] [Category* D] [Category* E] [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] (F : C ⥤ D) (G : D ⥤ E) [F.Monoidal] [G.Monoidal] : (F ⋙ G).Monoidal := inferInstance

-- Definition 2.4.8 · p. 31. A monoidal natural transformation preserves the unit and tensor comparison
-- maps.
#check NatTrans.IsMonoidal

-- Remark 2.4.9 · p. 32. The component at the unit intertwines the two unit comparisons.
#check NatTrans.IsMonoidal.unit

-- Remark 2.4.10 · p. 32. A quasi-inverse to a monoidal equivalence inherits a monoidal structure, with
-- monoidal unit and counit of the equivalence.
#check Functor.Monoidal

/-! ### §2.5. Examples of monoidal functors -/

-- Example 2.5.1 · p. 32. Forgetting a group action, or restricting it along a group homomorphism, commutes
-- with tensor products. The map below forgets to the underlying module.
#check forget₂ (Rep ℚ (Multiplicative ℤ)) (ModuleCat ℚ)

-- Example 2.5.2 · p. 32. Regrading along a homomorphism H → G adds together the components whose degrees
-- have the same image. Multiplication of degrees makes this functor monoidal.

-- Example 2.5.3 · p. 32. For finite-dimensional A, M acts on finite left modules by M ⊗[A] −.
-- The balanced map is natural in both inputs. Unrestricted modules are a separate case.
#check FiniteBimodule
#check FiniteEilenbergWatts.tensorFunctor
#check FiniteEilenbergWatts.tensorIncl_balance
#check FiniteEilenbergWatts.tensorIncl_naturality
#check FiniteEilenbergWatts.tensorIncl_map
#check FiniteEilenbergWatts.tensorIncl_universal

-- Proposition 2.5.4 · p. 32. Tensoring gives a monoidal equivalence from finite A-bimodules to
-- right-exact k-linear endofunctors of finite A-modules, for any finite-dimensional k-algebra A.
-- The inverse evaluates at A, with right multiplication inducing the second action (1.8.10).
-- In EGNO's order M ⊗[A] N acts by applying N first, then M.
#check FiniteEilenbergWatts.evaluation
#check FiniteEilenbergWatts.evaluation_obj_action
#check FiniteEilenbergWatts.existsUnique_extension
#check FiniteEilenbergWatts.leftTensorRegularIso
#check RightExactLinearFunctor.tensor_obj
#check FiniteEilenbergWatts.tensorUnit_action
#check FiniteEilenbergWatts.relativePair_balance
#check FiniteEilenbergWatts.relativePair_action
#check FiniteEilenbergWatts.relativePair_bimodule
#check FiniteEilenbergWatts.relativePair_tensorHom
#check FiniteEilenbergWatts.monoidalEquivalence
#check FiniteEilenbergWatts.finite_eilenbergWatts

-- Remark 2.5.5 · p. 32. For any unital k-algebra A, tensoring gives a k-linear monoidal
-- equivalence between k-central A-bimodules and right exact k-linear endofunctors
-- of all left A-modules commuting with filtered colimits. Every sum is a filtered
-- colimit of finite subsums. The inverse evaluates at A. The balanced universal
-- property identifies the transported tensor with the tensor product over A.
#check ModuleEilenbergWatts.preservesColimits
#check ModuleEilenbergWatts.evaluation_obj_action
#check ModuleEilenbergWatts.existsUnique_extension
#check ModuleEilenbergWatts.leftTensorRegularIso
#check ModuleEilenbergWatts.tensorIncl_universal
#check ModuleEilenbergWatts.relativePair_bimodule
#check ModuleEilenbergWatts.relativePair_tensorHom
#check ModuleEilenbergWatts.monoidalEquivalence
#check ModuleEilenbergWatts.eilenbergWatts

-- Example 2.5.6 · p. 33. A monoidal endomorphism of the identity on S-graded vector spaces scales the
-- s-piece by a multiplicative function S → k. These scalars can vanish away from the units of S.

/-! ### §2.6. Monoidal functors between categories of graded vector spaces -/

-- Proposition 2.6.1 · pp. 33–34. Functors between the skeletal groupoids fix A on arrows.
-- (i) For fixed f, an isomorphism exists exactly when the tensorator ratio has zero H² class.
-- When nonempty the isomorphism set is an H¹-torsor, with H¹ = Hom(G₁,A).
-- (ii) If [ω₁] = f∗[ω₂], the isomorphism classes of tensor structures form an H²-torsor.
-- (iii) Allowing relabeling by automorphisms of G gives H³(G,A)/Out(G).
#check SkeletalCocycle.eq_functor
#check SkeletalCocycle.eq_of_natTrans
#check SkeletalCocycle.gaugeEquiv
#check SkeletalCocycle.nonempty_monoidal_iff
#check SkeletalCocycle.isoEquiv
#check SkeletalCocycle.monoidalIso_iff_ratio_zero
#check AssociatorGauge.h1Equiv
#check SkeletalCocycle.monoidalIsoTorsor
#check SkeletalCocycle.structureClass_surjective
#check SkeletalCocycle.structureClass_eq_iff
#check SkeletalCocycle.structureClassTorsor
#check AssociatorGauge.classes_vsub
#check associatorAutAction_conj
#check SkeletalCocycle.equivalent_iff_outerOrbit
#check SkeletalCocycle.class_eq_iff
#check SkeletalCocycle.classification

-- Remark 2.6.2 · p. 34. The same classification applies to additive monoidal functors between the
-- linearized, cocycle-twisted graded categories.

-- Remark 2.6.3 · p. 34. Associator cocycles may be chosen normalized, with ω(g,1,h)=1, by changing by a
-- coboundary. Take μ(g,1) = ω(g,1,1) and μ(1,h) = ω(1,1,h)⁻¹. In EGNO’s corrected
-- convention the new representative is ω · d³(μ), with tensorator μ⁻¹ from the old one.
#check IsAssociatorCocycle.exists_normalizing_cochain
#check IsAssociatorCocycle.normalized_mul_coboundary
#check IsAssociatorCocycle.exists_normalized
#check SkeletalCocycle.equivalent_normalized
#check TwistedGradedVec.equivalent_normalized

-- Example 2.6.4 · p. 34. For G=ℤ/n and complex coefficients, H³(G,ℂˣ)≅ℤ/n. The automorphism x↦ax acts on
-- this parameter by a².

-- Exercise 2.6.5 · p. 34. Verify that the cyclic cocycles in Example 2.6.4, indexed by s ∈ ℤ/n,
-- represent all classes in H³(ℤ/n,ℂˣ).

-- Exercise 2.6.6 · p. 35. Write cocycles representing all classes in H²ᵐ⁺¹(ℤ/n,ℂˣ), m ≥ 1, using
-- powers of the integral degree-two class and the degree-one character.

-- Exercise 2.6.7 · p. 35. Compute H*(ℤ/n,kˣ) for algebraically closed k, distinguishing whether
-- the characteristic divides n. The comparison with roots of unity concerns positive degrees only.

/-! ### §2.7. Group actions on categories and equivariantization -/

-- Definition 2.7.1 · p. 35. A weak group action on C is a monoidal functor from the discrete monoidal
-- category of G to autoequivalences of C; a monoidal action uses monoidal autoequivalences.
#check CategoricalGroupAction
#check CategoricalGroupAction.equivalence
#check MonoidalGroupAction

-- Definition 2.7.2 · p. 35. An equivariant object is X with isomorphisms u_g:T_g X≅X satisfying u_g
-- T_g(u_h)=u_gh γ_g,h. Morphisms intertwine every u_g.
#check EquivariantObject
#check EquivariantObject.Hom
#check EquivariantObject.forget
#check EquivariantObject.tensorObj

-- Exercise 2.7.3 · p. 36. For k-linear autoequivalences, classify actions on Vec up to equivalence
-- by H²(G,kˣ). In the monoidal case every such action is equivalent to the trivial action.

/-! ### §2.8. The Mac Lane strictness theorem -/

-- Definition 2.8.1 · p. 36. Strictness requires the associator and unitors to be the identity arrows after
-- the corresponding object equalities. One can express this on the associated one-object bicategory.
#check fun (C : Type*) [Category* C] [MonoidalCategory C] ↦ Bicategory.Strict (MonoidalSingleObj C)

-- Example 2.8.2 · p. 36. Composition of endofunctors is strictly associative and unital; the constraints
-- are the identity components.
#check endofunctorMonoidalCategory

-- Example 2.8.3 · p. 36. Finite sets modeled by natural-number cardinalities have strict tensor mn; on
-- arrows the identification uses quotient and remainder.
#check finProdFinEquiv

-- Example 2.8.4 · p. 36. In the matrix model of finite vector spaces tensoring maps is the Kronecker
-- product.
#check Matrix.kronecker

-- Theorem 2.8.5 · p. 36. Words of objects under concatenation form a strict
-- monoidal category. Evaluating a word gives a strong monoidal equivalence with C.
#check Strictification.wordStrict
#check Strictification.strictMonoidalEquivalence
#check Strictification.strictMonoidalEquivalence_isMonoidal

-- Remark 2.8.6 · p. 38. A skeletal graded category with cohomologically nontrivial associator illustrates
-- why strictification can require additional isomorphic objects. On a covering group with
-- d³μ = f*ω, trivializing the associator also changes the tensor on arrows. For a : g → g′
-- and b : h → h′ it becomes ab μ(g,h) μ(g′,h′)⁻¹ (correction on p. 38).

-- Remark 2.8.7 · p. 39. Every category has a skeleton. Requiring strictness and skeletality simultaneously
-- can obstruct monoidal equivalence.
#check Skeleton

-- Exercise 2.8.8 · p. 39. Show every monoidal category is monoidally equivalent to a skeletal one
-- with identity unitors, by transporting along chosen representatives and tensor comparisons.

/-! ### §2.9. The coherence theorem -/

-- Exercise 2.9.1 · p. 39. Full parenthesizations of n ≥ 1 ordered factors correspond to binary
-- trees with n − 1 internal vertices. Their number is Catalan(n − 1), with the corrected index.
#check BinaryTree.treesOfNumNodesEq_card_eq_catalan

-- Theorem 2.9.2 · p. 40. Coherence says that parallel composites of associators, unitors and inverses have
-- the same value. In the free monoidal category each hom set is a subsingleton.
#check FreeMonoidalCategory.subsingleton_hom

-- Remark 2.9.3 · p. 40. Coherence identifies all parenthesizations, including insertions or deletions of
-- the unit.

/-! ### §2.10. Rigid monoidal categories -/

-- Definition 2.10.1 · p. 40. EGNO's left dual X* has evaluation X* ⊗ X → 𝟙 and coevaluation 𝟙 → X ⊗ X*.
-- The matching Mathlib class is HasRightDual X.
#check HasRightDual
#check ExactPairing

-- Definition 2.10.2 · p. 40. EGNO's right dual *X has evaluation X ⊗ *X → 𝟙. The matching Mathlib class is
-- HasLeftDual X.
#check HasLeftDual

-- Remark 2.10.3 · p. 40. An exact pairing between X and Y exhibits duality in both directions.
#check hasLeftDualRightDual
#check hasRightDualLeftDual

-- Exercise 2.10.4 · p. 41. In End(C), identify left and right duals of F with left and right
-- adjoints to F, respectively, in the book’s convention for composition.

-- Proposition 2.10.5 · p. 41. On either side, any two duals have a unique
-- isomorphism preserving evaluation and coevaluation.
#check existsUnique_rightDualIso
#check existsUnique_leftDualIso

-- Exercise 2.10.6 · p. 42. Transport both dual pairings along a strong monoidal functor, inserting
-- the tensor and unit comparisons in the evaluation and coevaluation.
#check mapExactPairing

-- Exercise 2.10.7 · p. 42. Both mates reverse composition. For either duality the dual of a tensor
-- product uses the duals of its factors in reverse order.
#check rightAdjointMate_comp
#check leftAdjointMate_comp
#check ExactPairing.tensor

-- Proposition 2.10.8 · p. 42. Duality moves tensor factors across Hom, naturally in the two free
-- variables. Both left and right tensoring adjunctions are available.
#check tensorLeftHomEquiv
#check tensorRightHomEquiv
#check tensorLeftAdjunction
#check tensorRightAdjunction

-- Remark 2.10.9 · p. 42. A pairing gives an adjunction on each side between the corresponding tensoring
-- functors.
#check tensorLeftAdjunction
#check tensorRightAdjunction

-- Remark 2.10.10 · p. 42. A dual represents the appropriate tensor-Hom functor, explaining uniqueness via
-- Yoneda.

-- Definition 2.10.11 · p. 42. An object is rigid if it has both duals. A rigid monoidal
-- category has this property at every object.
#check RigidCategory

-- Example 2.10.12 · p. 42. Finite-dimensional spaces have their ordinary vector-space duals. Mathlib
-- provides the book's left-dual instance.
#check FGModuleCat.rightRigidCategory

-- Example 2.10.13 · p. 43. The dual of a finite-dimensional group representation uses the inverse group
-- action on the dual vector space.
#check Representation.dual

-- Example 2.10.14 · p. 43. Vec_G is rigid exactly when every degree in the monoid is invertible.
-- In a group, δ_g pairs with δ_(g⁻¹). A homogeneous basis extends duality to all objects.
-- For normalized ω and identity coevaluation the evaluation scalar is ω(g,g⁻¹,g)⁻¹.
-- The rigidity checks are independent of that choice of normalization.
#check GradedVec.rigid_iff_isUnit
#check GradedVec.linePairing
#check GradedVec.rigid
#check TwistedGradedVec.rigid

-- Exercise 2.10.15 · p. 43. A monoidal transformation between strong monoidal functors on rigid
-- categories is invertible. Right rigidity of the source suffices.
#check Tannaka.isIso_of_monoidal

-- Exercise 2.10.16 · p. 43. An A-bimodule has a left dual exactly when it is finitely generated
-- projective as a right module, and conversely with the sides exchanged. For modules over
-- commutative A the two criteria coincide.

/-! ### §2.11. Invertible objects and Gr-categories -/

-- Definition 2.11.1 · p. 43. For an exact pairing, evaluation and coevaluation are isomorphisms exactly
-- when the object has a two-sided tensor inverse. Tensoring by such an object on either side gives an
-- equivalence.
#check IsTensorInvertible
#check isTensorInvertible_iff_pairing_isIso
#check IsTensorInvertible.isEquivalence_tensorLeft
#check IsTensorInvertible.isEquivalence_tensorRight

-- Example 2.11.2 · p. 44. A one-dimensional group representation has inverse its dual; in the
-- cocycle-twisted graded category, the inverse degree is g⁻¹. Given the tensor and unit isomorphisms
-- for homogeneous lines, their invertibility follows for every associator.
#check GradedVec.simple_tensorInvertible

-- Proposition 2.11.3 · p. 44. The dual of an invertible object is invertible, and its left and right duals
-- are isomorphic. The tensor product of two invertibles has an inverse obtained by reversing the order of
-- their inverses.
#check IsTensorInvertible.dual
#check IsTensorInvertible.dualIso
#check IsTensorInvertible.tensor

-- Definition 2.11.4 · p. 44. A categorical group is a monoidal groupoid all of whose objects are
-- tensor-invertible.
#check IsCategoricalGroup

-- Theorem 2.11.5 · p. 44. On the skeleton, object classes form G and unit automorphisms form
-- the G-module A. The associator satisfies the twisted cocycle equation (2.53). The corrected
-- classification allows isomorphisms f and φ of both groups, with φ intertwining the actions
-- and φ_*[ω] = f^*[ω′]. Thus triples are taken up to this relation.
#check IsCategoricalGroup.objectGroup
#check IsCategoricalGroup.scalar_tensorInverse
#check IsCategoricalGroup.coefficientAction
#check IsCategoricalGroup.associatorScalar_cocycle
#check CategoricalGroupModel.isCategoricalGroup
#check IsCategoricalGroup.reconstruction
#check IsTwistedThreeCocycle.pushforward_eq_pullback_iff
#check CategoricalGroupModel.equivalent_iff
#check CategoricalGroupTriple.classOf_eq_iff
#check CategoricalGroup.classification
#check CategoricalGroup.classification_classOf
#check CategoricalGroup.equivalent_iff

/-! ### §2.12. 2-categories -/

-- Definition 2.12.1 · p. 45. In a strict 2-category the composition and unit constraints of a bicategory
-- are identities.
#check Bicategory.Strict

-- Definition 2.12.2 · p. 45. A weak 2-category has associator and unitors for horizontal composition,
-- subject to the corrected pentagon and triangle. The 2-cells compose vertically in
-- each hom-category and horizontally by whiskering. Lean writes compositions in diagram order.
#check Bicategory.pentagon
#check Bicategory.triangle
#check Bicategory

-- Remark 2.12.3 · p. 46. The terminology 0-cells, 1-cells and 2-cells refers to objects, arrows and
-- morphisms between parallel arrows.

-- Example 2.12.4 · p. 46. Categories, functors and natural transformations give the strict 2-category Cat.
#synth Bicategory.Strict Cat

-- Example 2.12.5 · p. 46. Rings, bimodules and bimodule homomorphisms form a bicategory. Horizontal
-- composition tensors over the middle ring.
#check Bimod.tensorBimod

-- Example 2.12.6 · p. 46. Restricting a bicategory to the endomorphisms of an object yields a monoidal
-- category. Conversely, a monoidal category gives a one-object bicategory.
#check MonoidalSingleObj
#check EndMonoidal

/-! ### §2.13. Bibliographical notes -/

-- pp. 46–47. Notes on strictification, coherence, actions, duals and categorical groups.
end Chapter02

end books.Etingof_Tensor_Categories
