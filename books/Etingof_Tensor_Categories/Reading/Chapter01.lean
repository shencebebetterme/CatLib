/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 19:14:56 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.CompositionFactors
public import CatLib.CategoryTheory.Abelian.Coradical
public import CatLib.CategoryTheory.Abelian.Deligne
public import CatLib.CategoryTheory.Abelian.DeligneBiexact
public import CatLib.CategoryTheory.Abelian.DeligneExact
public import CatLib.CategoryTheory.Abelian.DeligneSquare
public import CatLib.CategoryTheory.Abelian.ExternalEnd
public import CatLib.CategoryTheory.Abelian.Filtrations
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import CatLib.CategoryTheory.Abelian.FiniteModuleDuality
public import CatLib.CategoryTheory.Abelian.FiniteOpposite
public import CatLib.CategoryTheory.Abelian.Gabber
public import CatLib.CategoryTheory.Abelian.KrullSchmidt
public import CatLib.CategoryTheory.Abelian.LinearFreydMitchell
public import CatLib.CategoryTheory.Abelian.LoewyLength
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import CatLib.CategoryTheory.Abelian.RepresentingGenerator
public import CatLib.CategoryTheory.Abelian.RightModuleTensor
public import CatLib.CategoryTheory.Abelian.TensorAdjunction
public import CatLib.CategoryTheory.Linear.CopowerYoneda
public import CatLib.CategoryTheory.Semisimple.Deligne
public import CatLib.GroupTheory.CyclicCohomology
public import CatLib.GroupTheory.ExtensionH2
public import CatLib.GroupTheory.NonabelianH1
public import CatLib.HopfAlgebra.BasicAlgebraUniqueness
public import CatLib.HopfAlgebra.Coalgebra
public import CatLib.HopfAlgebra.CoendCongr
public import CatLib.HopfAlgebra.ComoduleTensor.CorestrictionDominant
public import CatLib.HopfAlgebra.ComoduleTensor.Deligne
public import CatLib.HopfAlgebra.FiniteDualCoalgebra
public import CatLib.HopfAlgebra.GrouplikeLines
public import CatLib.HopfAlgebra.SkewPrimitiveNaturality
public import CatLib.HopfAlgebra.TaftWilson
public import CatLib.HopfAlgebra.Takeuchi
public import CatLib.Models.GradedVec.Finiteness
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra

namespace books.Etingof_Tensor_Categories

open CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ## Chapter 1. Abelian categories -/
section Chapter01
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ### §1.1. Categorical prerequisites and notation -/

-- pp. 1–2. EGNO writes the opposite category as the dual category Cᵛ. The general
-- corrections use “natural” and “functorial” interchangeably for morphisms of functors.
-- In an abelian category “injection” and “surjection” mean mono and epi.
-- An equivalence has a quasi-inverse and natural isomorphisms from the composites to the
-- identities. Local smallness bounds the hom types. Essential smallness also allows a small
-- choice of representatives.
#check CategoryTheory.Equivalence
#check CategoryTheory.LocallySmall
#check CategoryTheory.EssentiallySmall
#check CategoryTheory.NatTrans
#check Mono
#check Epi
#check Opposite

/-! ### §1.2. Additive categories -/

-- Definition 1.2.1 · p. 1. An additive category has additive hom groups, bilinear composition and finite
-- biproducts (including the empty biproduct).
#check Preadditive
#check HasFiniteBiproducts

-- Definition 1.2.2 · p. 2. Composition is bilinear over the ground field.
#check CategoryTheory.Linear

-- General correction 1. For finite-dimensional V the linear endofunctor V ⊗ −
-- satisfies Hom(Y,V ⊗ X) ≅ V ⊗ Hom(Y,X), naturally in both Y and X. The inverse
-- sends v ⊗ f to the composite of f with the column ι(v). The same object
-- represents linear families of maps out of X.
#check FiniteCopower.obj
#check FiniteCopower.functor
#check FiniteCopower.tensorHomEquiv
#check FiniteCopower.tensorHomEquiv_tmul
#check FiniteCopower.tensorHomEquiv_naturality
#check FiniteCopower.homEquiv

-- Definition 1.2.3 · p. 2. An additive functor preserves sums of arrows. Over k the maps on homs must also
-- preserve scalar multiplication.
#check Functor.Additive
#check Functor.Linear

-- Proposition 1.2.4 · p. 2. An additive functor carries a binary biproduct to a binary biproduct. Mathlib
-- gives the comparison in the opposite direction to the display.
#check Functor.mapBiprod
#check mapBiprod_naturality

/-! ### §1.3. Definition of abelian category -/

-- Definition 1.3.1 · p. 2. In an abelian category the map from the coimage of any morphism to its image is
-- invertible.
#check Abelian
#check Abelian.coimageImageComparison

-- Remark 1.3.2 · p. 3. Uniqueness of the image factorization gives the canonical intermediate object up to
-- unique compatible isomorphism.
#check Limits.IsImage.isoExt

-- Example 1.3.3 · p. 3. Abelian groups, modules and finite-dimensional vector spaces give abelian
-- categories. Here is the module instance over ℤ.
#synth Abelian (ModuleCat ℤ)

-- Definition 1.3.4 · p. 3. Vanishing of the kernel inclusion implies monicity. The dual criterion uses the
-- cokernel projection.
#check Abelian.mono_of_kernel_ι_eq_zero
#check Abelian.epi_of_cokernel_π_eq_zero
-- In an abelian category an arrow is invertible exactly when it is both mono and epi.
#check isIso_iff_mono_and_epi

-- Definition 1.3.5 · p. 3. Subobjects are represented by mono arrows up to isomorphism. Taking an epi
-- quotient gives a subquotient.
#check Subobject
#check IsSubquotientOf

-- Exercise 1.3.6 · p. 3. Subquotients of subquotients of Y are subquotients of Y. This includes
-- subobjects of quotients.
#check IsSubquotientOf.trans

-- A quotient Y/X is the cokernel of X ↪ Y. Objects of the direct sum of additive categories
-- are families with finite support, with componentwise morphisms. The sum is abelian exactly
-- when each summand is abelian.
#check cokernel

-- Definition 1.3.7 · p. 3. An abelian category is indecomposable if it does not split as a direct sum
-- of two nonzero abelian categories.
#check IsIndecomposableAbelianCategory

-- Theorem 1.3.8 · p. 3. Freyd–Mitchell gives an exact fully faithful embedding into a module category.
#check Abelian.freyd_mitchell

-- Remark 1.3.9 · p. 3. For a k-linear abelian category one can take a k-algebra and
-- a k-linear embedding. If the original embedding lands in R-modules, the images
-- of scalar endomorphisms commute with R. This gives an action of k ⊗[ℤ] R
-- without changing the underlying abelian groups. Any commutative base k works.
#check LinearFreydMitchell.action_tmul
#check LinearFreydMitchell.lift
#check linear_freyd_mitchell

-- Remark 1.3.10 · p. 3. The ring used by Freyd–Mitchell depends on the construction.
#check Abelian.FreydMitchell.EmbeddingRing

/-! ### §1.4. Exact sequences -/

-- Definition 1.4.1 · p. 4. Exactness at the middle means image equals kernel. A short exact sequence also
-- has a mono on the left and an epi on the right.
#check ShortComplex.exact_iff_isIso_imageToKernel'
#check ShortComplex.ShortExact

-- Definition 1.4.2 · p. 4. An extension of Y by X is a short exact sequence with outer terms X and Y, up
-- to isomorphism fixed at the ends. The map below assigns its Ext¹ class.
#check ShortComplex.ShortExact.extClass

-- Baer addition first pulls the sum of two extensions back along the diagonal of Y,
-- equivalently taking the kernel of πp − π′p′. Then quotient by the antidiagonal copy of X.
-- The correction on p. 4 changes the first of these two subobjects only.

-- Exercise 1.4.3 · p. 4. Verify that Baer addition gives an abelian group. For modules over a
-- k-algebra A with k algebraically closed, identify Ext¹(Y,X) with derivations A → Homₖ(Y,X)
-- modulo inner derivations. The description by derivations is open here.

/-! ### §1.5. Length of objects and the Jordan-Hölder theorem -/

-- Definition 1.5.1 · p. 5. A nonzero simple object has no proper nonzero subobjects. For objects of finite
-- length, semisimplicity means a finite direct sum of simples.
#check Simple
#check IsFiniteSemisimple

-- Lemma 1.5.2 · p. 5. A nonzero morphism between simple objects is an isomorphism. Consequently,
-- all morphisms between nonisomorphic simples vanish, and each simple object has a division ring
-- of endomorphisms.
#check isIso_of_hom_simple
#check isIso_iff_nonzero

section
variable {C : Type*} [Category* C] [Abelian C] (X : C) [Simple X]
#synth DivisionRing (End X)
end

-- Definition 1.5.3 · p. 5. A finite composition series builds X from zero by extensions with simple
-- quotients.
#check HasFiniteLength
#check ObjectCompositionSeries

-- Theorem 1.5.4 · p. 5. Any filtration of a finite-length object in an abelian category refines to
-- a composition series. Its multiset of simple factors is independent of the series. The
-- refinement contains every member of the prescribed finite chain of subobjects. Uniqueness holds
-- in any abelian category, including across isomorphic objects.
#check HasFiniteLength.exists_refinement
#check ObjectCompositionSeries.Contains
#check ObjectCompositionSeries.jordanHolder
#check ObjectCompositionSeries.jordanHolder_of_iso

-- Definition 1.5.5 · p. 5. The length counts successive simple factors in a composition series.
#check ObjectCompositionSeries.length

-- Definition 1.5.6 · p. 5. An indecomposable object admits no decomposition into two nonzero summands.
-- Mathlib additionally requires the object itself to be nonzero.
#check Indecomposable

-- Theorem 1.5.7 · p. 5. Every finite-length object is a finite direct sum of nonzero
-- indecomposable objects, with uniqueness up to permutation and isomorphism. Finite length gives
-- local endomorphism rings for the indecomposable summands. Any two decompositions admit a
-- bijection of index sets matching the summands up to isomorphism.
#check HasFiniteLength.exists_indecomposable_decomposition
#check HasFiniteLength.isLocalRing_end
#check HasFiniteLength.indecomposable_decomposition_unique

-- Definition 1.5.8 · p. 5. For a length category, the Grothendieck group is free abelian on simple
-- isomorphism classes. In finite abelian categories the class of an object is independent of its
-- composition series and additive along short exact sequences.
#check GrothendieckGroup
#check ObjectCompositionSeries.toGrothendieckGroup
#check objectGrothendieckClass
#check objectGrothendieckClass_shortExact
#check objectGrothendieckClass_eq

-- Example 1.5.9 · p. 6. The simple objects of Vec_S are the lines δₛ, one for each degree s.
-- Reindexing their classes gives Gr(Vec_S) ≃ S →₀ ℤ, the free abelian group on S.
#check GradedVec.line
#check GradedVec.simpleClassEquiv
#check GradedVec.grothendieckGroupEquiv

-- Exercise 1.5.10 · p. 6. For a finite-length abelian category prove uniqueness of its
-- decomposition into indecomposable blocks. Two simples belong to one block exactly when linked by
-- a chain of nonzero Ext¹ groups in either direction. For finite modules over a finite-dimensional
-- algebra over an algebraically closed field, identify blocks with characters of the center.

/-! ### §1.6. Projective and injective objects -/

-- Definition 1.6.1 · p. 6. An additive functor between abelian categories is left exact when it preserves
-- finite limits and right exact when it preserves finite colimits. For a contravariant functor
-- use the covariant functor Cᵒᵖ ⥤ D in these tests (correction on p. 6).
#check PreservesFiniteLimits
#check PreservesFiniteColimits
#check Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
#check Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi

-- Example 1.6.2 · p. 6. Covariant representables preserve limits; the analogous assertion for Hom(−,Y)
-- uses the opposite category.
#check yoneda_preservesLimits
#check coyoneda_preservesLimits

-- Example 1.6.3 · p. 6. For any ring A and right A-module M, tensoring with M sends
-- left A-modules to abelian groups and is right exact. Impose balancing on M ⊗[ℤ] V.
-- Currying gives the adjunction to Homℤ(M,−), so Exercise 1.6.4 applies.
#check RightModuleTensor.tensorFunctor
#check RightModuleTensor.balance
#check RightModuleTensor.existsUnique_lift
#check RightModuleTensor.map_tmul
#check RightModuleTensor.adjunction
#check RightModuleTensor.additive
#check RightModuleTensor.rightExact
#check RightModuleTensor.map_shortExact

-- Exercise 1.6.4 · p. 6. A left adjoint between abelian categories is right exact, and a right
-- adjoint is left exact. In fact the adjoints preserve all existing colimits and limits,
-- respectively.
#check Adjunction.leftAdjoint_preservesColimits
#check Adjunction.rightAdjoint_preservesLimits

-- Definition 1.6.5 · p. 6. Projectives lift maps along epimorphisms and injectives extend maps along
-- monomorphisms. These are the lifting formulations of exact Hom.
#check Projective
#check Injective

-- Definition 1.6.6 · p. 6. A projective cover is universal among projective epimorphisms in the sense of
-- epi factorizations. Locally finite categories have uniqueness up to isomorphism, and the cover of a
-- simple is indecomposable.
#check IsProjectiveCover
#check IsProjectiveCover.nonempty_iso
#check IsProjectiveCover.indecomposable

-- Definition 1.6.7 · p. 7. An injective hull is universal among injective embeddings in the sense of mono
-- factorizations.
#check IsInjectiveHull

/-! ### §1.7. Higher Ext groups and group cohomology -/

-- p. 7. Compute Extⁿ(M,N) from Hom(P•,N) for a projective resolution P• of M.
-- The result is independent of the resolution. Degree zero is Hom and degree one
-- classifies extensions as in §1.4. Short exact sequences in the second argument
-- yield long exact Ext sequences. Group cohomology uses the trivial first argument.
#check ProjectiveResolution
#check CategoryTheory.Abelian.Ext.addEquiv₀
#check CategoryTheory.Abelian.Ext.comp
#check CategoryTheory.Abelian.Ext.covariantSequence_exact
#check groupCohomologyIsoExt

-- Example 1.7.1 · p. 8. The low-degree inhomogeneous differentials give explicit cocycle equations. This
-- uses degrees 0 through 3 in Mathlib, one less than the book's differential indices.
#check groupCohomology.d₀₁
#check groupCohomology.d₁₂
#check groupCohomology.d₂₃
#check inhomogeneousCochains.d_hom_apply
#check fourthDifferential

-- Example 1.7.2 · p. 8. In degree zero one obtains invariants. For trivial action degree one gives
-- homomorphisms from the group. For arbitrary action it classifies splittings of A ⋊ G → G
-- up to A-conjugacy. H² classifies extensions of G by A inducing the given action.
-- A choice of section gives a factor set and changing the section contributes a
-- coboundary. Its crossed product recovers the extension. With trivial action these
-- are precisely the central extensions.
#check groupCohomology.H0Iso
#check groupCohomology.H1IsoOfIsTrivial
#check NonabelianH1.abelianClassification
#check ExtensionH2.hasAction_iff
#check ExtensionH2.factor_cocycle
#check ExtensionH2.factor_change
#check ExtensionH2.Crossed.equivOfFactor
#check ExtensionH2.extensionClass_eq_iff
#check ExtensionH2.extensionClass_eq_zero_iff
#check ExtensionH2.exists_representative
#check ExtensionH2.classification
#check ExtensionH2.hasAction_one_iff
#check ExtensionH2.centralClassification

-- Remark 1.7.3 · p. 8. With nonabelian coefficients a crossed homomorphism satisfies
-- a(gh) = a(g)·g(a(h)). Its class in H¹ corresponds to a splitting G → A ⋊ G up to
-- conjugacy by A. The action is (a • f)(g) = a f(g) g(a)⁻¹. For abelian coefficients
-- the resulting orbit set agrees with ordinary H¹ via the degree-one differential.
#check NonabelianH1.Cocycle
#check NonabelianH1.smul_val
#check NonabelianH1.splittingEquiv
#check NonabelianH1.classification
#check NonabelianH1.abelianEquiv

-- Example 1.7.4 · p. 8. For the trivial integral module of a cyclic group of order n, H⁰ is ℤ, positive
-- even cohomology is ℤ/n, and odd cohomology vanishes. In the periodic resolution the
-- generator acts trivially and the norm is multiplication by n.
#check Rep.FiniteCyclicGroup.groupCohomologyIsoEven
#check Rep.FiniteCyclicGroup.groupCohomologyIsoOdd
#check CyclicCohomology.zeroIso
#check CyclicCohomology.norm_apply
#check CyclicCohomology.odd
#check CyclicCohomology.even_presentation
#check CyclicCohomology.evenIso
#check CyclicCohomology.oddZMod
#check CyclicCohomology.evenZModIso

-- Exercise 1.7.5 · p. 8. Compute the cohomology ring H*(ℤ/n,ℤ) ≅ ℤ[x]/(nx), deg x = 2. The parity
-- formulas above give the groups. Identifying cup powers of x as generators remains separate.

/-! ### §1.8. Locally finite (artinian) and finite abelian categories -/

-- Definition 1.8.1 · p. 9. Local finiteness means hom-finiteness and finite length of each object.
#check CatLib.LocallyFinite

-- Remark 1.8.2 · p. 9. EGNO uses “artinian category” for its locally finite k-linear abelian categories.

-- Definition 1.8.3 · p. 9. Full faithfulness defines injectivity. A functor is surjective when
-- every target object is a subquotient of an image object.
#check Functor.FullyFaithful
#check IsDominant

-- Proposition 1.8.4 · p. 9. Nonisomorphic simple objects have zero Hom space. Over an
-- algebraically closed field, each endomorphism of a simple in a locally finite category is a
-- scalar multiple of the identity.
#check finrank_hom_simple_simple_eq_zero_of_not_iso
#check endomorphism_simple_eq_smul_id
#check split_of_isAlgClosed

-- Definition 1.8.5 · p. 9. A k-linear abelian category is finite if it is k-linearly
-- equivalent to finite-dimensional left modules over some finite-dimensional k-algebra.
-- For such algebras these are precisely the finitely generated modules. Reconstruction
-- with a projective separator proves the equivalence with the intrinsic criterion of 1.8.6.
#check HasFiniteAlgebraPresentation
#check finiteAbelian_fgModuleCat
#check FiniteAbelianCategory.essentiallySmall
#check finiteAbelianCategory_iff_hasFiniteAlgebraPresentation

-- Definition 1.8.6 · p. 9. The intrinsic conditions are local finiteness, finitely many simple classes,
-- and projective covers for all simples. These give enough projectives by induction on length.
#check FiniteAbelianCategory
#check presentationOfSimpleCovers

-- p. 10, after 1.8.6. Every exact faithful k-linear functor F to finite-dimensional
-- vector spaces is Hom(P,−) for a projective generator P, unique up to a unique
-- compatible isomorphism. Evaluation at the universal vector identifies End(F)
-- with End(P)ᵐᵒᵖ since the natural transformations act by precomposition.
#check FiniteAbelianCategory.exists_projective_separator
#check FiniteAbelianCategory.represented_by_projective_generator
#check unique_representing_iso
#check representedEndAlgEquiv

-- Remark 1.8.7 · p. 10. The opposite of a finite abelian category is finite.
-- On finite modules over A this is vector-space duality into modules over Aᵐᵒᵖ.
-- Intrinsically one uses the same length on the opposite and turns an injective
-- cogenerator into a projective generator. Dualizing projective covers now gives
-- injective hulls for all objects.
#check FiniteModuleDuality.equivalence
#check FiniteModuleDuality.equivalence_linear
#check FiniteModuleDuality.equivalence_inverse_linear
#check FiniteModuleDuality.dualEquiv
#check FiniteModuleDuality.dualEquiv_smul
#check FiniteModuleDuality.dualEquiv_map
#check LocallyFinite.op
#check FiniteAbelianCategory.op
#check SimpleProjectiveCovers.choose
#check FiniteAbelianCategory.exists_projective_cover
#check IsProjectiveCover.unop
#check FiniteAbelianCategory.exists_injective_hull

-- Definition 1.8.8 · p. 10. A tensor-representable additive k-linear functor from finite A-modules to
-- finite B-modules is naturally isomorphic to V ⊗ₐ − for a (B,A)-bimodule V.
#check FiniteEilenbergWatts.Presentation
#check FiniteEilenbergWatts.rightAction
#check FiniteEilenbergWatts.pureTensor
#check FiniteEilenbergWatts.balance
#check FiniteEilenbergWatts.naturality
#check FiniteEilenbergWatts.universal
#check FiniteEilenbergWatts.TensorRepresentable

-- Remark 1.8.9 · p. 10. An additive k-linear functor from finite A-modules to finite vector
-- spaces is tensor-representable iff it has a right adjoint. The proof also allows finite
-- B-modules in the target and uses the regular module as a projective separator.
#check FiniteEilenbergWatts.regular_isSeparator
#check FiniteEilenbergWatts.tensorRepresentable_iff_isLeftAdjoint

-- Proposition 1.8.10 · p. 10. For finite-dimensional A and B an additive k-linear functor on the
-- finite module categories is tensor-representable exactly when it is right exact. Use V = F(A)
-- with right action induced by right multiplication. Finite free presentations give the balanced
-- tensor universal property naturally in X. The proof works over left Noetherian rings and checks
-- agreement of the two k-actions for algebras.
#check GeneratesByFiniteSums
#check FiniteEilenbergWatts.regular_projective
#check FiniteEilenbergWatts.regular_generates
#check TensorPresentation.existsUnique_desc
#check TensorPresentation.nonempty_iff
#check FiniteEilenbergWatts.canonical
#check FiniteEilenbergWatts.canonical_pureTensor
#check FiniteEilenbergWatts.presentation_iff
#check FiniteEilenbergWatts.tensorRepresentable_iff

-- Corollary 1.8.11 · p. 10. For a finite k-linear abelian source, every left-exact
-- additive k-linear vector-valued functor with finite-dimensional values is naturally
-- isomorphic, by linear maps, to Hom(T,−).
#check FiniteLeftAdjoint.vectorFunctor_represented

-- Remark 1.8.12 · p. 11. Yoneda identifies transformations from Hom(V,−) to Hom(W,−) with arrows W ⟶ V.
-- Formula (1.7) then recovers a composition multiplicity from Hom out of a projective cover in a split
-- category. Over an arbitrary field the dimension includes the factor dim End(X).
#check coyonedaEquiv
#check SimpleProjectiveCovers.count_factors_of_split
#check SimpleProjectiveCovers.count_factors_mul_finrank_end

-- Definition 1.8.13 · p. 11. The projective Grothendieck group is free on isomorphism classes of
-- indecomposable projectives. Tensoring over ℤ with a coefficient field K gives the virtual
-- projectives over K. The category may be defined over another field.
#check IndecomposableProjectiveClass
#check ProjectiveGrothendieckGroup
#check VirtualProjective

-- Definition 1.8.14 · p. 11. The Cartan matrix records the multiplicity of a simple Y in the projective
-- cover of a simple X.
#check SimpleProjectiveCovers.cartan

-- Proposition 1.8.15 · p. 11. For two exact faithful functors from a finite category to finite
-- vector spaces, tensoring natural endomorphisms identifies End(F₁) ⊗ End(F₂) with the
-- endomorphisms of their external product. Evaluation at representing objects proves bijectivity.
-- The algebra equivalence acts on pure tensors by the displayed component formula. Left exactness
-- suffices and the two finite source categories may differ.
#check externalEndAlgHom_bijective_of_represented
#check externalEndAlgEquiv
#check externalEndAlgEquiv_tmul_app
#check externalEndAlgEquiv_tmul_apply

-- Exercise 1.8.16 · p. 11. Prove the endomorphism algebra comparison of Proposition 1.8.15 on
-- elementary tensors.
#check externalEndAlgEquiv
#check externalEndAlgEquiv_tmul_app

-- Proposition 1.8.17 · p. 11. If every object of a locally finite abelian category occurs as a
-- subquotient of a finite sum of copies of a single G, the category has a projective generator and
-- is finite. Following Gabber (Deligne, §§2.14–2.16), maximize dim Hom(P,G) over essential
-- epimorphisms P → S onto a fixed simple S. The resulting P is projective.
#check IsSubquotientGenerator
#check IsSubquotientGenerator.finite_simples
#check IsEssentialEpi.exists_restriction
#check IsEssentialEpi.hom_bound
#check IsEssentialEpi.exists_maximal
#check IsEssentialEpi.isIso_of_hom_bound
#check IsEssentialEpi.projective_of_maximal
#check IsSubquotientGenerator.exists_cover
#check IsSubquotientGenerator.finiteAbelian
#check IsSubquotientGenerator.exists_projective_separator

-- Definition 1.8.18 · p. 11. The image of an exact functor is the full subcategory on subquotients of its
-- values.
#check subquotientImage

-- Proposition 1.8.19 · p. 12. The subquotient image of an exact functor from a finite abelian
-- category to a locally finite one is finite. The image of a separator generates by subquotients,
-- so 1.8.17 applies. Additivity and preservation of epimorphisms suffice.
#check subquotientImage.isSubquotientOf_iff
#check subquotientImage.exists_subquotientGenerator
#check subquotientImage.finiteAbelian_of_locallyFinite

/-! ### §1.9. Coalgebras -/

-- Definition 1.9.1 · p. 12. The linear comultiplication and counit obey coassociativity and the two counit
-- laws.
#check Coalgebra

-- Definition 1.9.2 · p. 12. A right comodule has coaction V → V ⊗ C. For a left comodule the coalgebra
-- factor is on the left. The coalgebra is a right comodule over itself.
#check RightCoaction
#check RightCoaction.regular

-- Exercise 1.9.3 · p. 12. Dualize a coalgebra to an algebra and a finite-dimensional algebra to a
-- coalgebra. Left and right comodules give right and left modules over the dual respectively, with
-- a converse in finite dimension. See the finite-comodule comparison below.

-- Exercise 1.9.4 · p. 12. Each coalgebra is a sum of finite-dimensional subcoalgebras, and
-- similarly for comodules. In the hint take the outer pairs cᵢ⁽¹⁾ ⊗ cᵢ⁽³⁾ linearly independent.
-- The check covers the coalgebra assertion.
#check FiniteSubcoalgebra.exists_mem

-- Proposition 1.9.5 · p. 12. Finite-dimensional comodules over a coalgebra form a locally finite
-- abelian category. This category is finite if the coalgebra is finite dimensional. Both
-- handedness conventions are covered by finite rational modules over the dual algebra. Rationality
-- gives tensor coactions and the same intertwiners. Finite-dimensionality of the coalgebra is used
-- only for the finiteness assertion.
#check FiniteRightComodule
#check FiniteLeftComodule
#check finiteRational.locallyFinite
#check finiteRational.finiteAbelian
#check finiteRational.iff_coact
#check finiteRational.intertwiner_iff
#check FiniteRightComodule.coaction
#check FiniteLeftComodule.coaction
#check RightCoaction.toFiniteRightComodule
#check LeftCoaction.toFiniteLeftComodule

-- Exercise 1.9.6 · p. 13. For a coalgebra map f, show that corestriction of finite comodules is
-- dominant in the sense of 1.8.3 exactly when f is surjective. Corestriction maps each
-- coefficient space by f. Taking their sum recovers the range of f, even in infinite
-- dimension. The criterion for dominance uses finite sums and subquotients.
#check FiniteRightComodule.corestrictEquiv_smul
#check FiniteRightComodule.coefficientSpace_corestrict
#check FiniteRightComodule.iSup_coefficientSpace_corestrict
#check FiniteRightComodule.dominant_corestrict_iff

-- Definition 1.9.7 · p. 13. A grouplike g satisfies Δg=g⊗g and εg=1. Over a field the latter follows from
-- the former and g ≠ 0.
#check IsGroupLikeElem

-- Remark 1.9.8 · p. 13. Taking the span is a bijection between grouplikes
-- and one-dimensional subcoalgebras. On each line the counit selects its unique grouplike.
#check groupLikeEquivSubcoalgebraLine

-- Example 1.9.9 · p. 13. On the free vector space with basis X, the coproduct of a basis vector x is x ⊗
-- x. These basis vectors are all the grouplikes. The formula is checked for basis vectors below.
#check MonoidAlgebra.comul_single

-- Definition 1.9.10 · p. 13. The (g,h)-skew-primitives form a linear subspace. For grouplike g and h the
-- coproduct equation implies the counit condition.
#check Coalgebra.skewPrimitive
#check Coalgebra.isSkewPrimitiveElem_iff_comul_eq_tmul_add_tmul

-- Remark 1.9.11 · p. 13. Every scalar multiple of g−h is (g,h)-skew-primitive.
#check trivialSkewPrimitive

-- Proposition 1.9.12 · p. 13. Modulo the line spanned by g−h, (g,h)-skew-primitives identify with
-- Ext¹(h,g) of the associated one-dimensional right comodules. The Yoneda model takes short exact
-- sequences modulo isomorphisms fixing both ends. Changing a lift adds a multiple of g−h. The
-- linear equivalence respects Baer sum, scalar pushout and corestriction along coalgebra maps.
#check GrouplikeExtension.coefficient_change
#check GrouplikeExtension.ofSkewPrimitive
#check GrouplikeExtension.equivalent_iff_classOf_eq
#check GrouplikeExtension.skewPrimitiveEquiv
#check GrouplikeExtension.yonedaClass_add_iff
#check GrouplikeExtension.yonedaClass_smul_iff
#check GrouplikeExtension.yonedaClass_eq_zero_iff
#check GrouplikeExtension.skewPrimitiveEquiv_naturality

-- Definition 1.9.13 · p. 13. A pointed coalgebra has only one-dimensional simple right comodules.
#check IsPointedCoalgebra

-- Remark 1.9.14 · p. 13. Over an algebraically closed field a finite-dimensional coalgebra
-- is pointed iff its dual algebra is basic, equivalently commutative modulo its Jacobson
-- radical. The quotient criterion works for arbitrary coalgebras. The forward implication
-- holds over every field.
#check IsPointedCoalgebra.commutative_mod_jacobson
#check isPointedCoalgebra_iff_commutative_mod_jacobson

-- Theorem 1.9.15 · p. 14. An essentially small locally finite category over the book's
-- algebraically closed field is equivalent to finite comodules for a pointed coalgebra, unique up
-- to isomorphism. In finite dimension this gives a unique basic algebra. Take injective envelopes
-- of the simples in Ind(Cᵒᵖ). The associated exact functor to vector spaces takes simples to lines,
-- so 1.10.1 gives a pointed coalgebra. Mixed matrix coefficients identify any two such functors,
-- hence the coalgebras. The proof works more generally when all simples are split.
#check maximal_mono_restriction
#check exists_injective_envelope
#check RestrictedHom.simple_ind
#check RestrictedHom.cover_op
#check RestrictedHom.finrank_rep
#check SimpleLine.finite
#check SimpleLine.faithful
#check exists_simpleLine_functor
#check exists_pointedCoalgebra_of_split
#check exists_pointedCoalgebra
#check MatrixCoefficient.simpleCoefficients_independent
#check MatrixCoefficient.simpleLine_unique
#check pointedCoalgebra_unique
#check pointedCoalgebra_unique_of_presentations
#check FiniteAbelianCategory.basicGenerator
#check FiniteAbelianCategory.basicFiber
#check FiniteAbelianCategory.finrank_basicFiber_obj_simple
#check MatrixCoefficient.isPointedCoalgebra_of_finrank_simple
#check MatrixCoefficient.coend_finiteDimensional
#check finiteRational.eq_isFG
#check FiniteRightComodule.dualEquivalence
#check MatrixCoefficient.dualModuleEquivalence
#check FiniteAbelianCategory.basicCoend_pointed
#check FiniteAbelianCategory.basicAlgebra_finite
#check FiniteAbelianCategory.basicAlgebra_commutative_mod_jacobson
#check FiniteAbelianCategory.basicEquivalence
#check FiniteAbelianCategory.basicEquivalence_linear
#check FiniteAbelianCategory.nonempty_iso_of_finrank_simple
#check MatrixCoefficient.coendCongr
#check MatrixCoefficient.coendCongr_coeff
#check moduleFiberEndAlgEquiv
#check basicAlgebra_unique

/-! ### §1.10. The Coend construction -/

-- In (1.9), choose representatives of the essentially small source. The diagram for End(F)
-- has the two maps End(FX) → Hom(FX,FY) ← End(FY) given by composing with F(f).
-- Take its limit for End(F) and the colimit of the dual diagram for Coend(F).
#check MatrixCoefficient.relation
#check MatrixCoefficient.endEquivDual

-- Theorem 1.10.1 · p. 14. An exact faithful k-linear functor from an essentially small k-linear
-- abelian category to finite vector spaces makes the category locally finite and identifies it
-- with the finite right comodules of its coend. The coend is constructed as a filtered colimit of
-- duals of pointed fibers. A vanishing coefficient has a single morphism witnessing it. This lifts
-- invariant subspaces, so the exact, faithful and dominant comparison is a k-linear equivalence.
-- This proof uses images in place of the sketched cotensor inverse.
#check LocallyFinite.of_faithful_exact
#check coend
#check MatrixCoefficient.bifunctor
#check MatrixCoefficient.Coend
#check MatrixCoefficient.coeff
#check MatrixCoefficient.relation
#check MatrixCoefficient.endEquivDual
#check MatrixCoefficient.splitCoeff_eval
#check MatrixCoefficient.comul_coeff
#check MatrixCoefficient.coalgebra
#check MatrixCoefficient.coaction
#check MatrixCoefficient.coact_natural
#check MatrixCoefficient.contract_evaluate
#check MatrixCoefficient.comparison
#check finiteRational.subquotient_of_coefficients
#check finiteRational.dominant_of_separates
#check MatrixCoefficient.comparison_dominant
#check MatrixCoefficient.pointedCowedgeIsColimit
#check MatrixCoefficient.hasCoend
#check MatrixCoefficient.coeff_eq_zero_iff
#check MatrixCoefficient.image_of_invariant
#check MatrixCoefficient.comparison_liftsSubobjects
#check MatrixCoefficient.comparison_preservesFiniteLimits
#check MatrixCoefficient.comparison_preservesFiniteColimits
#check MatrixCoefficient.comparison_linear
#check isEquivalence_of_dominant_of_liftsSubobjects
#check MatrixCoefficient.reconstruction
#check MatrixCoefficient.equivalence

-- Exercise 1.10.2 · p. 15. For the exact faithful k-linear F of 1.10.1 show that I represents
-- F(−)* and is injective, F(I) is the coend coalgebra, I has the indicated left coaction and
-- cotensor with I is quasi-inverse to F. Identify I for finite or affine algebraic groups with
-- 𝒪(G) under right translation. These explicit identifications are separate from the equivalence
-- above.

/-! ### §1.11. Deligne’s tensor product of locally finite abelian categories -/

-- Definition 1.11.1 · p. 15. The exterior product is linear and right exact in each variable.
-- Restriction along it is an equivalence between right-exact linear functors out of the product
-- and right-exact bilinear functors out of the two factors, including their natural
-- transformations.
#check DeligneTensorProduct
#check DeligneTensorProduct.lift
#check DeligneTensorProduct.liftIso
#check DeligneTensorProduct.existsUnique_natTrans

-- Proposition 1.11.2 · pp. 15–16. The locally finite Deligne product exists and is unique
-- up to compatible equivalence. Coalgebras realize it by tensor product. The exterior product
-- is biexact with the tensor Hom formula, and biexact bifunctors induce exact functors.
-- For (i), use essentially small models as in 1.9.15. For (iii), prove the universal property
-- on finite subcoalgebras using regular generators, then glue the lifts and transformations.
-- For (iv), extend the tensor of contravariant Hom functors. For (v), test on simple pairs
-- and induct on the length of the quotient.
#check exists_deligneTensorProduct
#check exists_deligneTensorProduct_of_split
#check DeligneTensorProduct.ofEquivalences
#check DeligneTensorProduct.ofSquare
#check RightCoaction.exterior
#check FiniteRightComodule.exteriorBilinear
#check FiniteRightComodule.exterior_exact_left
#check FiniteRightComodule.exterior_exact_right
#check FiniteRightComodule.dualRegular_one
#check FiniteRightComodule.IsRegularGenerator.tensor
#check FiniteRightComodule.IsRegularGenerator.mapTensor_bijective
#check DeligneTensorProduct.universal_of_projective_generators
#check FiniteRightComodule.finiteDeligne
#check FiniteSubcoalgebra.exists_mem
#check FiniteRightComodule.exists_finite_stage
#check FiniteRightComodule.exists_finite_tensor_stage
#check FiniteRightComodule.corestrictExterior
#check FiniteRightComodule.subcoalgebraStages
#check FiniteRightComodule.stage_universal
#check DeligneStages.deligne
#check FiniteRightComodule.deligne
#check DeligneTensorProduct.comparison
#check DeligneTensorProduct.comparisonTensorIso
#check DeligneTensorProduct.ofSplitSemisimple
#check DeligneTensorProduct.simpleEquiv
#check DeligneTensorProduct.simpleEquivRepIso
#check DeligneTensorProduct.exteriorHomEquiv
#check DeligneTensorProduct.exteriorHomEquiv_tmul
#check DeligneTensorProduct.exterior_biexact
#check DeligneTensorProduct.exists_iso_simple_pair
#check DeligneTensorProduct.preservesFiniteLimits_of_biexact
#check DeligneTensorProduct.lift_exact

/-! ### §1.12. The finite dual of an algebra -/

-- Definition 1.12.1 · p. 16. The finite dual consists of the linear forms vanishing on a two-sided ideal
-- of finite codimension.
#check finiteDual

-- Proposition 1.12.2 · p. 16. Transposed multiplication takes values in the
-- tensor square of the finite dual. Together with evaluation at the unit it
-- defines a coalgebra for an arbitrary algebra over a field.
#check FiniteDual.coalgebra
#check FiniteDual.comul_eval
#check FiniteDual.counit_apply

-- Remark 1.12.3 · p. 16. If the algebra has no nonzero finite-dimensional
-- modules, its finite dual is the zero subspace.
#check FiniteDual.eq_bot_of_no_finite_dimensional_modules

/-! ### §1.13. Pointed coalgebras and the coradical filtration -/

-- Definition 1.13.1 · p. 16. The socle filtration starts with the maximal semisimple subobject; each
-- next layer is the socle of the preceding quotient.
#check IsSocle
#check HasFiniteLength.exists_semisimple_socle
#check exists_semisimple_socle
#check IsSocle.semisimple
#check IsSocleLayer
#check IsSocleLayer.unique
#check IsSocleLayer.exists_layer
#check exists_socleLayer_top
#check loewyLength
#check loewyLength_spec
#check loewyLength_le

-- Definition 1.13.2 · p. 17. Filtering by the number of socle layers gives the categorical coradical
-- filtration. Matrix coefficients of comodules in each stage give the coalgebra filtration.
#check coradicalFiltration
#check coradicalFiltration_mono
#check mem_coradicalFiltration_iff_loewyLength_le

-- Exercise 1.13.3 · p. 17. (i) Relate the filtration to annihilators of powers of the dual
-- radical, including the infinite-dimensional case. (ii) Prove compatibility with Δ. (iii) Show C₀
-- is the direct sum of simple subcoalgebras and deduce independence of grouplikes. (iv) Compare
-- the coend, matrix coefficient and recursive constructions. The checks cover the dual filtration,
-- its exhaustion and independence.
#check coalgebraCoradicalFiltration
#check coalgebraCoradicalFiltration_mono
#check coalgebraCoradicalFiltration_exhaustive
#check linearIndep_groupLikeVal

-- The recursion starts at n = 0. Equation (1.11) reads gr(C) = ⨁ᵢ≥₀ Cᵢ/Cᵢ₋₁ with C₋₁ = 0.
-- Its degree filtration is its coradical filtration. A graded coalgebra with this property
-- is coradically graded. A lifting of a graded coalgebra D is a coalgebra C with gr(C) ≅ D.

-- Definition 1.13.4 · p. 18. A cosemisimple coalgebra is a direct sum of simple subcoalgebras. The Lean
-- predicate uses the equivalent formulation in the book: every subcomodule of a finite-dimensional
-- comodule has a complementary subcomodule.
#check IsCosemisimpleCoalgebra

-- Proposition 1.13.5 · p. 18. A locally finite category is semisimple iff its first two coradical
-- stages coincide. The corresponding coalgebra criterion is C₀=C₁. The categorical equivalence
-- holds in every abelian length category by splitting extensions in the first layer. For arbitrary
-- coalgebras, the dual filtration gives C₀ = C₁ iff J(C*) = 0. This is equivalent to the existence
-- of stable complements in all finite-dimensional comodules.
#check coradical_of_nonsplit_extension
#check semisimple_iff_coradical_eq
#check LocallyFinite.semisimple_iff_coradical_eq
#check coalgebraCoradical_eq_iff_jacobson
#check Coradical.regular_semisimple_of_jacobson_eq_bot
#check IsCosemisimpleCoalgebra.semisimple_module
#check cosemisimple_iff_jacobson_eq_bot
#check cosemisimple_iff_coradical_eq

-- Corollary 1.13.6 · p. 18. For a pointed coalgebra the grouplikes form a basis of C₀, and C₁/C₀
-- is the direct sum of the (g,h)-skew primitives modulo k(g−h) over ordered grouplike pairs. A
-- non-cosemisimple pointed coalgebra has a nontrivial skew primitive. The grouplike coordinates
-- separate C₀ and give weight vectors modulo C₀. Each weight is in the span of grouplikes and skew
-- primitives. Left and right coordinates isolate each ordered pair, proving directness. The
-- quotient uses the dual filtration from Exercise 1.13.3(i).
#check linearIndep_groupLikeVal
#check groupLikeEquivSubcoalgebraLine
#check IsPointedCoalgebra.coradical_zero_eq_span
#check skewPrimitive_mem_coradical_one
#check IsPointedCoalgebra.coradical_one_le_span
#check mem_span_skewPrimitive_of_weight
#check TaftWilson.coradical_one_eq_span
#check TaftWilson.directSumMap_injective
#check TaftWilson.layerEquiv
#check TaftWilson.directSumMap_layerEquiv
#check TaftWilson.exists_nontrivial_skewPrimitive

-- Exercise 1.13.7 · p. 18. For pointed C and n ≥ 1 show that Cₙ is spanned by x with Δx = g ⊗ x +
-- x ⊗ h + w for grouplikes g,h and w ∈ Cₙ₋₁ ⊗ Cₙ₋₁. The preceding result treats n = 1.

-- Proposition 1.13.8 · p. 18. A coalgebra homomorphism that is injective on the first coradical
-- stage C₁ is injective on the whole coalgebra. Use the dual description C₁ = (J(C*)²)⊥ of
-- Exercise 1.13.3(i). The algebra lemma lifts surjectivity modulo the radical square. Finite
-- quotients of the dual detect individual vectors, so C may be infinite dimensional. The
-- comparisons in Exercise 1.13.3(iv) are separate.
#check mem_coalgebraCoradicalFiltration
#check surjective_of_surjective_mod_square
#check surjective_of_surjective_mod_jacobson_sq_algHom
#check Coradical.surjective_on_quotient
#check injective_of_injOn_coradical_one

/-! ### §1.14. Bibliographical notes -/

-- p. 19. Notes on abelian categories, representation theorems and the coradical filtration.
end Chapter01

end books.Etingof_Tensor_Categories
