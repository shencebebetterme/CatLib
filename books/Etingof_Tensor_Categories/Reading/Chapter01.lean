module

public import CatLib.CategoryTheory.Abelian.KrullSchmidt
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion

public import CatLib.CategoryTheory.Semisimple.Deligne

public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import CatLib.HopfAlgebra.GrouplikeLines
public import CatLib.HopfAlgebra.FiniteDualCoalgebra
public import CatLib.HopfAlgebra.Coalgebra
public import CatLib.CategoryTheory.Abelian.CompositionFactors
public import CatLib.CategoryTheory.Abelian.Deligne
public import CatLib.CategoryTheory.Abelian.Filtrations
public import CatLib.Models.GradedVec.Finiteness
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.CategoryTheory.Abelian.FreydMitchell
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

-- pp. 1–2. EGNO writes the opposite category as the dual category Cᵛ. A natural transformation is a morphism of functors.
#check CategoryTheory.NatTrans
#check Opposite

/-! ### §1.2. Additive categories -/

-- Definition 1.2.1 · p. 1. An additive category has additive hom groups, bilinear composition and finite
-- biproducts (including the empty biproduct).
#check Preadditive
#check HasFiniteBiproducts

-- Definition 1.2.2 · p. 2. Composition is bilinear over the ground field.
#check CategoryTheory.Linear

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

-- Definition 1.3.5 · p. 3. Subobjects are represented by mono arrows up to isomorphism. Taking an epi
-- quotient gives a subquotient.
#check Subobject
#check IsSubquotientOf

-- Definition 1.3.7 · p. 3. An abelian category is indecomposable if it does not split as a direct sum
-- of two nonzero abelian categories.
#check IsIndecomposableAbelianCategory

-- Theorem 1.3.8 · p. 3. Freyd–Mitchell gives an exact fully faithful embedding into a module category.
#check Abelian.freyd_mitchell

-- Remark 1.3.9 · p. 3. Statement only. For a k-linear category one can choose the embedding ring to be a
-- k-algebra and the embedding to be k-linear.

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

/-! ### §1.6. Projective and injective objects -/

-- Definition 1.6.1 · p. 6. An additive functor between abelian categories is left exact when it preserves
-- finite limits and right exact when it preserves finite colimits.
#check PreservesFiniteLimits
#check PreservesFiniteColimits

-- Example 1.6.2 · p. 6. Covariant representables preserve limits; the analogous assertion for Hom(−,Y)
-- uses the opposite category.
#check yoneda_preservesLimits
#check coyoneda_preservesLimits

-- Example 1.6.3 · p. 6. Statement only for arbitrary bimodules. Tensoring left modules with a fixed right
-- module preserves cokernels and thus is right exact.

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

-- p. 7. The higher extension groups admit Yoneda composition. For group modules they compute group cohomology.
#check CategoryTheory.Abelian.Ext.comp
-- Example 1.7.1 · p. 8. The low-degree inhomogeneous differentials give explicit cocycle equations. This
-- is the degree-one differential.
#check groupCohomology.d₁₂

-- Example 1.7.2 · p. 8. In degree zero one obtains invariants. For trivial action degree one gives
-- homomorphisms from the group. The extension classification in degree two is stated in the text.
#check groupCohomology.H0Iso
#check groupCohomology.H1IsoOfIsTrivial

-- Remark 1.7.3 · p. 8. With nonabelian coefficients a crossed homomorphism satisfies a(gh)=a(g)·g(a(h)).

-- Example 1.7.4 · p. 8. For the trivial integral module of a cyclic group of order n, H⁰ is ℤ, positive
-- even cohomology is ℤ/n, and odd cohomology vanishes. Mathlib computes both parities for any module by a
-- periodic resolution.
#check Rep.FiniteCyclicGroup.groupCohomologyIsoEven
#check Rep.FiniteCyclicGroup.groupCohomologyIsoOdd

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

-- Definition 1.8.5 · p. 9. A k-linear abelian category is finite if it is k-linearly equivalent to
-- finite-dimensional left modules over some finite-dimensional k-algebra. Over such an algebra the
-- finite modules are exactly the finitely generated ones. The equivalence with the intrinsic criterion
-- in 1.8.6 remains unproved here.
#check HasFiniteAlgebraPresentation
#check FiniteAbelianCategory

-- Definition 1.8.6 · p. 9. The intrinsic conditions are local finiteness, finitely many simple classes,
-- and projective covers for all simples. These give enough projectives by induction on length.
#check FiniteAbelianCategory
#check presentationOfSimpleCovers

-- Remark 1.8.7 · p. 10. Simple projective covers can be chosen in a finite abelian category. The text also
-- identifies the opposite of a finite module category using the opposite algebra, and concludes the
-- existence of injective hulls.
#check SimpleProjectiveCovers.choose

-- Definition 1.8.8 · p. 10. A tensor-representable additive k-linear functor from finite A-modules to
-- finite B-modules is naturally isomorphic to V ⊗ₐ − for a (B,A)-bimodule V.

-- Remark 1.8.9 · p. 10. Statement only. An additive k-linear functor from finite A-modules to finite
-- vector spaces is tensor-representable exactly when it has a right adjoint.

-- Proposition 1.8.10 · p. 10. Statement only. For finite-dimensional A and B an additive k-linear functor
-- on the finite module categories is tensor-representable exactly when it is right exact.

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

-- Proposition 1.8.15 · p. 11. Statement only. For two exact faithful functors from a finite category to
-- finite vector spaces, tensoring natural endomorphisms identifies End(F₁) ⊗ End(F₂) with the
-- endomorphisms of their external product.

-- Proposition 1.8.17 · p. 11. Statement only. If every object of a locally finite abelian category occurs
-- as a subquotient of a finite sum of copies of a single X, the category has a projective generator and
-- is finite.
-- The separator criterion proves the final step once one constructs a projective separator.
#check FiniteAbelianCategory.ofProjectiveSeparator

-- Definition 1.8.18 · p. 11. The image of an exact functor is the full subcategory on subquotients of its
-- values.
#check subquotientImage

-- Proposition 1.8.19 · p. 12. Statement only. The subquotient image of an exact functor from a finite
-- abelian category to a locally finite one is finite.

/-! ### §1.9. Coalgebras -/

-- Definition 1.9.1 · p. 12. The linear comultiplication and counit obey coassociativity and the two counit
-- laws.
#check Coalgebra

-- Definition 1.9.2 · p. 12. A right comodule has coaction V → V ⊗ C. For a left comodule the coalgebra
-- factor is on the left. The coalgebra is a right comodule over itself.
#check RightCoaction
#check RightCoaction.regular

-- Proposition 1.9.5 · p. 12. Statement only. Finite-dimensional comodules over a coalgebra form a locally
-- finite abelian category; this category is finite if the coalgebra is finite dimensional.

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

-- Proposition 1.9.12 · p. 13. Statement only. Modulo the line spanned by g−h, (g,h)-skew-primitives
-- identify with Ext¹(h,g) of the associated one-dimensional right comodules.

-- Definition 1.9.13 · p. 13. A pointed coalgebra has only one-dimensional simple right comodules.
#check IsPointedCoalgebra

-- Remark 1.9.14 · p. 13. Statement only over the book's algebraically closed field. A finite-dimensional
-- coalgebra is pointed precisely when its dual algebra is basic, equivalently its quotient by the radical
-- is commutative.

-- Theorem 1.9.15 · p. 14. Statement only. An essentially small locally finite category over the book's
-- algebraically closed field is equivalent to finite comodules for a pointed coalgebra, unique up to
-- isomorphism. In finite dimension this gives a unique basic algebra.

/-! ### §1.10. The Coend construction -/

-- Theorem 1.10.1 · p. 14. Statement only. Coend reconstruction identifies an essentially small
-- k-linear abelian category equipped with an exact faithful k-linear functor to finite vector
-- spaces with the finite right comodules of its coend.
#check coend

/-! ### §1.11. Deligne’s tensor product of locally finite abelian categories -/

-- Definition 1.11.1 · p. 15. The exterior product is linear and right exact in each variable.
-- Restriction along it is an equivalence between right-exact linear functors out of the product
-- and right-exact bilinear functors out of the two factors, including their natural
-- transformations.
#check DeligneTensorProduct
#check DeligneTensorProduct.lift
#check DeligneTensorProduct.liftIso
#check DeligneTensorProduct.existsUnique_natTrans

-- Proposition 1.11.2 · p. 15. The locally finite Deligne product exists and is unique up to unique
-- compatible equivalence. Coalgebras realize it by tensor product. The external product is biexact
-- with the tensor Hom formula, and biexact bifunctors induce exact functors. Partial proof. The
-- comparison gives uniqueness. CatLib constructs split semisimple products and labels their
-- simples. General coalgebra realization, exactness and Hom comparison remain.
#check DeligneTensorProduct.comparison
#check DeligneTensorProduct.comparisonTensorIso
#check DeligneTensorProduct.ofSplitSemisimple
#check DeligneTensorProduct.simpleEquiv
#check DeligneTensorProduct.simpleEquivRepIso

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
#check IsSocleLayer
#check IsSocleLayer.unique

-- Definition 1.13.2 · p. 17. Filtering by the number of socle layers gives the categorical coradical
-- filtration. Matrix coefficients of comodules in each stage give the coalgebra filtration.
#check coradicalFiltration
#check coradicalFiltration_mono

-- Definition 1.13.4 · p. 18. A cosemisimple coalgebra is a direct sum of simple subcoalgebras. The Lean
-- predicate uses the equivalent formulation in the book: every subcomodule of a finite-dimensional
-- comodule has a complementary subcomodule.
#check IsCosemisimpleCoalgebra

-- Proposition 1.13.5 · p. 18. Statement only. A locally finite category is semisimple iff its first two
-- coradical stages coincide; the corresponding coalgebra criterion is C₀=C₁.

-- Corollary 1.13.6 · p. 18. For a pointed coalgebra the grouplikes form a basis of C₀. The
-- quotient C₁/C₀ is the sum over ordered grouplike pairs of skew-primitives modulo trivial ones.
-- Mathlib proves linear independence. Partial proof. Grouplikes classify subcoalgebra lines and
-- are independent. Identify the coradical span and compute the next layer.
#check linearIndep_groupLikeVal
#check groupLikeEquivSubcoalgebraLine

-- Proposition 1.13.8 · p. 18. Statement only. A coalgebra homomorphism that is injective on the first
-- coradical stage C₁ is injective on the whole coalgebra.

/-! ### §1.14. Bibliographical notes -/

-- p. 19. Notes on abelian categories, representation theorems and the coradical filtration.
end Chapter01

end books.Etingof_Tensor_Categories
