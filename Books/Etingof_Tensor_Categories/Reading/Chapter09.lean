module

public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.TensorCategory.Classification
public import CatLib.FusionCategory.Center.DimensionSquare
public import CatLib.FusionCategory.Center.FormalCodegreeFusion
public import CatLib.FusionCategory.Center.FormalCodegreeTrace
public import CatLib.RepresentationTheory.ClassOperators

namespace Books.Etingof_Tensor_Categories

open CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ## Chapter 9. Fusion categories -/

section Chapter09

open CategoryTheory MonoidalCategory

/-! ### §9.1. Ocneanu rigidity (absence of deformations) -/

-- Proposition 9.1.1 · p. 275. Statement only. A separable algebra object has zero positive Hochschild
-- cohomology. The bimodule splitting used by the contraction is the condition in §7.8.
#check IsSeparableAlgebraObject

-- Remark 9.1.2 · p. 276. Projectivity of the regular bimodule also yields vanishing of its higher
-- self-Ext groups.

-- Theorem 9.1.3 · p. 276. Statement only. Positive-degree Davydov–Yetter cohomology vanishes for a
-- multifusion category over an algebraically closed field of characteristic zero.

-- Theorem 9.1.4 · p. 276. Statement only. Ocneanu rigidity excludes nontrivial deformations. Only
-- finitely many equivalence classes of multifusion categories have any prescribed based
-- Grothendieck ring.

-- Theorem 9.1.5 · p. 277. Statement only. Tensor functors between two fixed multifusion categories
-- are deformation-rigid and have only finitely many isomorphism classes.

-- Corollary 9.1.6 · p. 277. Statement only. Finite semisimple module categories are rigid. There
-- are finitely many at fixed rank and finitely many indecomposable ones up to equivalence.

-- Corollary 9.1.7 · p. 277. Statement only. In characteristic zero there are only finitely many
-- isomorphism classes of semisimple Hopf algebras of fixed dimension.

-- Corollary 9.1.8 · p. 277. Statement only. Multifusion categories, tensor functors between them
-- and semisimple Hopf algebras in characteristic zero admit number-field models.

/-! ### §9.2. Induction to the center -/

-- Lemma 9.2.1 · p. 278. Statement only. For the regular bimodule, the internal Hom of V,W is ⨁_X X
-- ⊠ (*V ⊗ *X ⊗ W), over the simple classes of C.

-- Proposition 9.2.2 · p. 278. The right adjoint to central forgetting has underlying
-- object the direct sum of the conjugates (X ⊗ Y) ⊗ X* over the simple classes X.
#check FusionCenter.inductionAdjunction
#check FusionCenter.centralInductionObj
#check FusionCenter.inductionEnd

-- Transfer endomorphisms of the induced unit multiply with the fusion coefficients.
-- The transfer trace vanishes on a nonunit simple.
#check FusionCenter.transferEnd_fusion
#check FusionCenter.transferEnd_trace_nonunit

-- Remark 9.2.3 · p. 278. Induction of the unit gives an algebra in the center; its underlying
-- algebra is the sum of the matrix algebras X ⊗ X*.

-- Lemma 9.2.4 · p. 278. Statement only. The half-braiding of I(1) is obtained by tensoring the
-- comparison of the two free Hopf bimodule functors in (7.55).

/-! ### §9.3. Duality for fusion categories -/

-- Lemma 9.3.1 · p. 279. Statement only. From any natural identification φ with the double dual, the
-- summandwise map in (9.7) identifies I(1) with its double dual inside the center.

-- Theorem 9.3.2 · p. 279. The center of every fusion category over an algebraically
-- closed field of characteristic zero is fusion. The regular trace splits the central
-- induction unit because the paired global dimension is nonzero.
#check fusionCategory_center
#check FusionCenter.fusion_of_dimension_ne_zero

-- Corollary 9.3.3 · p. 279. Statement only. The dual of a fusion category relative to a finite
-- semisimple module category is multifusion.

-- Proposition 9.3.4 · p. 280. The square formula for a spherical pivot over ℂ,
-- and the corresponding formula for a self-dual ring character.
#check FusionCenter.center_ribbon_globalDimension_square
#check FusionCenter.center_globalDimension_square

-- Corollary 9.3.5 · p. 280. Statement only. In a ribbon fusion category the ratio dim(C)/dim(X) is
-- an algebraic integer for every simple X.

-- Corollary 9.3.6 · p. 280. Statement only over a general algebraically closed field of characteristic
-- zero. The dimension of an irreducible representation of a finite group divides its order. Kostrikin
-- proves the complex case using class operators and character orthogonality.
#check CatLib.FiniteGroupCharacter.characterDegreeDividesOrder

-- Theorem 9.3.7 · p. 281. Statement only. For spherical fusion C the class equation is dim(C) = 1 +
-- ∑_{Z≠1} [F(Z):1] dim(Z), over simple central Z. Each nonzero summand dimension divides dim(C) in
-- the algebraic integers.

-- Example 9.3.8 · p. 281. For Rep(G), each conjugacy class spans a simple subobject of I(1) of
-- dimension equal to the size of that class. Summing gives the class equation.

-- Proposition 9.3.9 · p. 281. Statement only. For an indecomposable semisimple module category, C
-- and its relative dual have the same categorical dimension.

-- Lemma 9.3.10 · p. 281. Statement only. Rationally the forgetful map from Gr(Z(C)) surjects onto
-- the center of Gr(C).

-- Theorem 9.3.11 · p. 281. Statement only. For an irreducible representation L of Gr(C), there is a
-- root of unity ξ such that every trace of the action of Gr(C) on L belongs to ℤ[ξ].

-- Corollary 9.3.13 · p. 282. Statement only. Each irreducible representation of Gr(C) is defined
-- over a cyclotomic field.

-- Corollary 9.3.14 · p. 282. Statement only. The FP dimensions of objects of a fusion category
-- belong to ℤ[ξ] for a single root of unity ξ.

/-! ### §9.4. Pseudo-unitary fusion categories -/

-- Proposition 9.4.1 · p. 282. Statement only. For complex fusion C, |X|² ≤ FPdim(X)² for simple X, and summing
-- gives dim(C) ≤ FPdim(C). Ingredients for the two sides.
#check squaredNormOfIso
#check fusionFPDim

-- Proposition 9.4.2 · p. 282. Statement only. For a complex fusion category the quotient
-- dim(C)/FPdim(C) is an algebraic integer at most one.

-- Remark 9.4.3 · p. 283. Equality of the two total dimensions forces termwise equality of squared
-- norms and squared simple FP dimensions.

-- Definition 9.4.4 · p. 283. A complex fusion category is pseudo-unitary when its categorical and
-- Frobenius–Perron dimensions coincide.
#check IsPseudoUnitary

-- Example 9.4.5 · p. 283. The category of complex representations of a finite group is
-- pseudo-unitary.

-- Remark 9.4.7 · p. 283. The unitary structure of a C*-fusion category implies pseudo-unitarity via
-- positive quantum dimensions.

/-! ### §9.5. Canonical spherical structure -/

-- Proposition 9.5.1 · p. 284. Statement only. A pseudo-unitary category has a unique spherical
-- structure whose simple dimensions equal the positive FP dimensions.

/-! ### §9.6. Integral and weakly integral fusion categories -/

-- Definition 9.6.1 · p. 285. Integrality tests the FP dimension of every object. Weak integrality
-- tests the global FP dimension. The implication from integral to weakly integral follows by
-- summing squares.
#check IsIntegralFusion
#check IsWeaklyIntegralFusion
#check IsIntegralFusion.isWeaklyIntegral

-- Remark 9.6.4 · p. 285. Integral fusion categories are exactly those realized as representations
-- of finite-dimensional semisimple quasi-Hopf algebras.

-- Proposition 9.6.5 · p. 285. Statement only. A complex weakly integral fusion category is
-- pseudo-unitary.

-- Corollary 9.6.6 · p. 286. Statement only. In particular its spherical structure with positive
-- simple dimensions is unique.

-- Corollary 9.6.7 · p. 286. Statement only. Over a field of characteristic zero a
-- finite-dimensional semisimple Hopf algebra has involutory antipode.

-- Remark 9.6.8 · p. 286. Since the antipode squared is the identity, its trace in characteristic
-- zero is the nonzero ordinary dimension, giving cosemisimplicity.

-- Proposition 9.6.9 · p. 286. In a weakly integral fusion category, each simple
-- dimension is the square root of a positive integer. The square class of that
-- integer gives the degree of the simple in a faithful grading.
#check IsWeaklyIntegralFusion.simple_fpDim_sqrt
#check IsWeaklyIntegralFusion.exists_squareClassGrading

-- Corollary 9.6.10 · p. 286. Odd integral global dimension forces all object
-- FP dimensions to be integers.
#check isIntegralFusion_of_odd_globalFPDim

-- Proposition 9.6.11 · p. 286. Statement only. Passing to a dual relative to an indecomposable
-- semisimple module category preserves both integrality and weak integrality.

/-! ### §9.7. Group-theoretical fusion categories -/

-- Definition 9.7.1 · p. 287. Group-theoretical fusion categories are exactly the categories Morita
-- equivalent to pointed fusion categories. Here Morita equivalence uses the equivalent center
-- criterion (8.12.3); pointed categories themselves give examples.
#check IsGroupTheoreticalFusion
#check groupTheoretical_of_pointed

-- Example 9.7.2 · p. 287. For the subgroup L, the coboundary of ψ is the inverse of ω restricted
-- to L. The orbits Lg under left multiplication label the simple left A(L,ψ)-modules of this
-- right module category.

-- Remark 9.7.3 · p. 287. For ω = 1, conjugating L and pulling ψ back by inverse conjugation gives
-- the equivalence criterion. The general twisted case has additional cocycle terms.

-- Example 9.7.4 · p. 288. Simple objects of the dual are described by L-double cosets and
-- irreducible projective representations of the stabilizer L ∩ gLg⁻¹ with the induced multiplier.

-- Remark 9.7.6 · p. 288. Equivariantization can carry a group-theoretical category outside the
-- group-theoretical class.

-- Remark 9.7.7 · p. 288. Group-theoretical categories are integral by Morita invariance of
-- integrality.

-- Definition 9.7.8 · p. 289. Definition in prose. A quotient multifusion category D of C is the
-- target of a surjective tensor functor; its diagonal components are called components of a
-- quotient.

-- Proposition 9.7.9 · p. 289. Statement only. Group-theoretical fusion categories are closed under
-- fusion subcategories and diagonal components of quotients.

/-! ### §9.8. Weakly group-theoretical fusion categories -/

-- Definition 9.8.1 · p. 289. A weakly group-theoretical category has a nilpotent Morita partner. A
-- solvable one has a partner constructed by successive faithful cyclic extensions.
#check IsWeaklyGroupTheoreticalFusion
#check IsSolvableFusion
#check IsCyclicFusionExtension

-- Remark 9.8.2 · p. 289. Weakly group-theoretical categories have integral total FP dimension since
-- their nilpotent partners do. Every nilpotent category is its own witness.
#check weaklyGroupTheoretical_of_nilpotent

-- Lemma 9.8.3 · p. 289. Statement only. If A is a G-extension of A₀ and B₀ is Morita equivalent to
-- A₀, then some G-extension of B₀ is Morita equivalent to A.

-- Proposition 9.8.4 · p. 290. Statement only. Weakly group-theoretical categories are closed under
-- graded extensions, equivariantization, Morita equivalence, tensor products, centers,
-- subcategories and components of quotients.

-- Proposition 9.8.5 · p. 290. Statement only. Solvability is preserved under extensions or
-- equivariantizations by solvable groups, Morita equivalence, tensor products, subcategories and
-- components of quotients. Vec_G^ω and Rep(G) are solvable iff G is solvable; every nontrivial
-- solvable fusion category has a nontrivial invertible.

-- Question 9.8.6 · p. 291. The book asks whether all semisimple Hopf representation categories are
-- weakly group-theoretical, and asks the analogous question for quasi-Hopf algebras. The checked
-- proposition states the Hopf version using reconstruction from a fiber functor.
#check WeaklyGroupTheoreticalFiberQuestion

/-! ### §9.9. Symmetric and Tannakian fusion categories -/

-- Example 9.9.1 · p. 291. In the pointed example symmetry means trivial polarization. More
-- generally a central involution z in G changes the symmetry of Rep(G) by the parity sign to form
-- Rep(G,z).

-- Remark 9.9.2 · p. 291. Rep(G,z) consists of super-representations of G on which z acts by the
-- parity operator.

-- Example 9.9.3 · p. 291. For C₂ and its nontrivial element, the resulting symmetric category is
-- sVec.

-- Definition 9.9.5 · p. 292. Definition in prose. Symmetric and exterior powers in characteristic
-- zero are maximal quotients of tensor powers with trivial and sign symmetric-group actions,
-- respectively.

-- Remark 9.9.6 · p. 292. They are the homogeneous pieces of the quotients of the tensor algebra by
-- the quadratic relations id−σ and id+σ.

-- Corollary 9.9.11 · p. 294. Statement only. Symmetric fusion categories in characteristic zero are
-- integral.

-- Example 9.9.12 · p. 294. A pointed braided fusion category with quadratic form q is positive
-- precisely when q is identically one.

-- Corollary 9.9.13 · p. 294. Statement only. For a positive symmetric fusion category and dim(X) =
-- d ≥ 0, the (d+1)-st exterior power of X vanishes.

-- Corollary 9.9.14 · p. 294. Statement only. There is a unique parity grading of a complex
-- symmetric fusion category with positive even part and strictly negative dimensions for nonzero
-- odd objects.

-- Definition 9.9.16 · p. 295. Tannakian means admitting a braided fiber functor to
-- finite-dimensional ordinary vector spaces.
#check IsTannakian

-- Remark 9.9.17 · p. 295. This symmetric fiber functor carries the extra requirement of preserving
-- the given symmetry.

-- Definition 9.9.19 · p. 295. Definition in prose. The regular algebra A_F is the algebra
-- associated to a symmetric fiber functor F by its adjoint-at-the-unit construction.

-- Theorem 9.9.22 · p. 295. Statement only. A positive symmetric fusion category in characteristic
-- zero admits a symmetric fiber functor, unique up to isomorphism, and the functor to
-- representations of its tensor automorphism group is an equivalence.

-- Remark 9.9.23 · p. 295. Doplicher–Roberts reconstruction gives an analogous characterization of
-- compact-group representations in the symmetric C*-setting.

-- Corollary 9.9.24 · p. 296. Statement only. If the quadratic function of a pointed braided fusion
-- category is identically one, it admits a braided tensor functor to Vec.

-- Corollary 9.9.25 · p. 296. Statement only. A symmetric fusion category in characteristic zero is
-- braided equivalent to Rep(G,z) for a finite group with distinguished central involution (possibly
-- the identity), unique up to isomorphism.

-- Theorem 9.9.26 · p. 297. Statement only. Every symmetric fusion category in characteristic zero
-- admits a super fiber functor, unique up to isomorphism, yielding reconstruction as Rep(G_F,z_F).

-- Proposition 9.9.28 · p. 297. Statement only. A finite-dimensional triangular semisimple Hopf
-- algebra over the standing field is obtained from a finite group, central parity element and twist
-- of its group algebra.

-- Remark 9.9.29 · p. 297. The twists appearing in this classification are described by the
-- subgroup-and-cocycle correspondence of 7.12.24.

-- Lemma 9.9.31 · p. 297. Statement only. For a surjective braided tensor functor between symmetric
-- fusion categories, its source is Tannakian iff its target is.

-- Corollary 9.9.32 · p. 297. Statement only. Odd total FP dimension forces a symmetric fusion
-- category to be Tannakian. Otherwise the positive component is either the whole category or has
-- half its dimension.

-- Remark 9.9.34 · p. 298. In positive characteristic symmetric fusion categories can fail to be
-- integral and can lack a fiber functor to ordinary vector spaces.

/-! ### §9.10. Existence of a fiber functor -/

-- Example 9.10.1 · p. 298. In the ind-completion of Vec one can use arbitrary commutative
-- k-algebras. Symmetric algebras are examples of commutative ind-algebras.

-- Example 9.10.6 · p. 299. The symmetric algebra of an A-module is a commutative A-algebra.

-- Lemma 9.10.8 · p. 299. Statement only. For rigid M one can extend scalars to an algebra B where
-- the unit splits off M_B iff every nonnegative symmetric power of M is nonzero.

-- Corollary 9.10.9 · p. 300. Statement only. For positive integral dimension d and each 0 ≤ i ≤ d,
-- a scalar extension splits off i unit summands from X.

-- Lemma 9.10.10 · p. 300. Statement only. In a positive symmetric fusion category all of X becomes
-- a sum of d units at i = d.

-- Corollary 9.10.11 · p. 300. Statement only. One common algebra A trivializes all objects of the
-- positive symmetric fusion category, with free rank given by their dimensions.

-- Corollary 9.10.13 · p. 301. Statement only. There is a braided tensor functor from a positive
-- symmetric fusion category to free finite-rank modules over a commutative k-algebra.

/-! ### §9.11. Deligne’s theorem for infinite categories -/

-- Definition 9.11.1 · p. 302. Subexponential growth in the book means the composition lengths of
-- tensor powers of each X admit a bound b_X^n for all n, with b_X > 0.
#check HasSubexponentialGrowth

-- Example 9.11.2 · p. 302. The length of V^{⊗n} in Vec is (dim V)ⁿ, so nonzero V admits the optimal
-- base dim(V); zero V admits any positive base.

-- Lemma 9.11.3 · p. 302. Statement only. A quasi-tensor functor into a finite tensor category
-- supplies the exponential bound by the FP dimension of its image.

-- Theorem 9.11.4 · p. 302. Statement only. A symmetric tensor category of subexponential growth in
-- characteristic zero has a super fiber functor unique up to isomorphism.

-- Theorem 9.11.5 · p. 302. Statement only. The same existence and uniqueness hold when every object
-- is annihilated by some Schur functor.

-- Proposition 9.11.6 · p. 303. Statement only. Subexponential growth implies the Schur-vanishing
-- condition.

-- Remark 9.11.7 · p. 303. Reconstruction yields the classification of triangular finite-dimensional
-- Hopf algebras in characteristic zero, including nonsemisimple ones.

-- Theorem 9.11.9 · p. 303. Statement only. The reconstructed supergroup with parity element has
-- representation category symmetrically equivalent to the original category.

-- Remark 9.11.10 · p. 304. For representations of an affine supergroup the reconstruction adds the
-- parity automorphism by a semidirect C₂; the central parity element records how it acts on
-- objects.

-- Definition 9.11.11 · p. 304. Definition in prose. For a commutative Hopf superalgebra A, the
-- group functor represented by A on commutative superalgebras is the proalgebraic supergroup
-- Spec(A).

/-! ### §9.12. The Deligne categories Rep(St ), Rep(GLt ), Rep(Ot ), Rep(Sp2t ) -/

-- Lemma 9.12.1 · p. 306. Statement only. Compose partition diagrams by gluing and deleting isolated
-- middle blocks; each deleted block contributes one scalar factor t.

-- Example 9.12.2 · p. 306. With boundary colors fixed as in the book, two disconnected middle
-- components have independent colors, giving n² compatible assignments.
#check partitionExampleCoefficient

-- Remark 9.12.3 · p. 307. End([m]) in the partition diagram category is the partition algebra
-- P_{m,t}.

-- Definition 9.12.4 · p. 307. Deligne's symmetric-group category is the idempotent completion of
-- the additive partition-diagram category. Mathlib supplies the idempotent-completion construction.
#check Idempotents.Karoubi

-- Theorem 9.12.5 · p. 307. Statement only. Indecomposables are labeled by partitions, with generic
-- polynomial dimensions. Away from nonnegative integers the category is semisimple; at n the
-- functor to Rep(S_n) kills the negligible objects and realizes the surviving simples.

-- Remark 9.12.6 · p. 307. At nonnegative integer parameters the comparison to Rep(S_n) is additive
-- and symmetric monoidal but may fail to be faithful.

-- Remark 9.12.7 · p. 307. The partition λ is viewed at large n by adding a long first row of length
-- n−|λ|.

-- Remark 9.12.8 · p. 308. End([r,s]) is the walled Brauer algebra; duality interchanges the two
-- colors in oriented diagrams.

-- Definition 9.12.9 · p. 308. The interpolated GL category is the Karoubi envelope of the additive
-- completion of its oriented-diagram category.
#check Idempotents.Karoubi

-- Theorem 9.12.10 · p. 308. Statement only. For t outside ℤ this category is semisimple. Additive
-- symmetric monoidal functors out of it correspond to objects of dimension t in a rigid symmetric
-- target.

-- Definition 9.12.12 · p. 310. Definition in prose. The orthogonal Deligne category is obtained by
-- taking the additive and idempotent completions of the orthogonal diagram category.

-- Theorem 9.12.13 · p. 310. Statement only. For nonintegral t the orthogonal and symplectic
-- interpolation categories are semisimple. Their universal objects of dimension t carry,
-- respectively, a symmetric or skew-symmetric nondegenerate pairing.

-- Remark 9.12.15 · p. 311. The dimensions of spaces of invariant tensors give superexponential
-- growth in these generic Deligne categories, excluding a supergroup realization.

/-! ### §9.13. Recognizing group-theoretical fusion categories -/

-- Proposition 9.13.1 · p. 311. Statement only. If a Tannakian Rep(G) in Z(C) lands in Vec under
-- forgetting, C is a faithful G-extension.

-- Proposition 9.13.2 · p. 312. Statement only. For a nondegenerate braided fusion category
-- containing Rep(G), de-equivariantization has faithful G-grading.

-- Definition 9.13.4 · p. 313. A Lagrangian subcategory is Tannakian and equals its centralizer. The
-- predicate tests the essential image of a fully faithful braided tensor embedding.
#check IsLagrangianEmbedding

-- Proposition 9.13.5 · p. 313. Statement only. A nondegenerate braided C is braided equivalent to
-- the center of a pointed fusion category exactly when it contains a Lagrangian subcategory.

-- Corollary 9.13.6 · p. 313. Statement only. C is group-theoretical exactly when its center
-- contains a Lagrangian subcategory.

-- Proposition 9.13.8 · p. 313. Statement only. For integral C, it suffices to find a
-- self-centralizing fusion subcategory of Z(C).

/-! ### §9.14. Fusion categories of prime power dimension -/

-- Proposition 9.14.1 · p. 314. Statement only. A fusion category of FP dimension pⁿ with n ≥ 1 has
-- a faithful cyclic grading of order p.

-- Corollary 9.14.3 · p. 314. Statement only. Prime-power FP dimension implies nilpotence. The categorical upper
-- central series used in the conclusion is defined in Chapter 4.
#check IsNilpotentFusion

-- Remark 9.14.4 · p. 314. The group-theoretic specialization states that finite p-groups are
-- nilpotent.
#check IsPGroup.isNilpotent

-- Corollary 9.14.5 · p. 314. Statement only. If FPdim(C) is prime p, C is the category of
-- C_p-graded vector spaces with associator twisted by some 3-cocycle.

-- Corollary 9.14.6 · p. 314. Statement only. A semisimple quasi-Hopf algebra of prime dimension in
-- characteristic zero is twist equivalent to the cyclic group algebra with associator given by a
-- 3-cocycle.

-- Corollary 9.14.7 · p. 314. Statement only. A Hopf algebra of prime dimension over the standing
-- algebraically closed field of characteristic zero is the cyclic group algebra.

-- Conjecture 9.14.8 · p. 315. The book conjectures the same classification for arbitrary finite
-- tensor categories of prime FP dimension. By 9.14.5 the remaining assertion is semisimplicity. The
-- proposition records this conjecture.
#check PrimeDimensionSemisimplicityConjecture

-- Proposition 9.14.9 · p. 315. Statement only. In dimension p² a fusion category is pointed, except
-- that for p = 2 the Ising categories also occur.

-- Corollary 9.14.10 · p. 315. Statement only. Semisimple Hopf algebras of dimension p² in
-- characteristic zero are the group algebras of the two abelian groups of that order over the
-- standing field.

-- Remark 9.14.11 · p. 315. Taft algebras give nonsemisimple examples of dimension p².

-- Proposition 9.14.12 · p. 315. Statement only. For maximal symmetric K in a nilpotent braided
-- fusion category, the adjoint of K′ is contained in K.

-- Corollary 9.14.13 · p. 316. Statement only. The centralizer K′ then has a faithful grading with
-- neutral component K by an abelian group, uniquely up to equivalence.

-- Theorem 9.14.14 · p. 316. Statement only. If integral braided C contains symmetric K with (K′)_ad
-- ⊆ K then C is group-theoretical.

-- Corollary 9.14.15 · p. 316. Statement only. Integral nilpotent braided fusion categories are
-- group-theoretical.

-- Corollary 9.14.16 · p. 317. Statement only. Every integral fusion category of prime-power FP
-- dimension is group-theoretical.

-- Remark 9.14.17 · p. 317. For odd prime-power FP dimension, integrality follows already from
-- 9.6.10.

/-! ### §9.15. Burnside’s theorem for fusion categories -/

-- Lemma 9.15.1 · p. 317. Statement only. Simple objects of relatively prime dimensions in an
-- integral braided category either have scalar double braiding or their S-entry vanishes.

-- Corollary 9.15.2 · p. 317. Statement only. An integral nondegenerate braided category with a
-- simple of dimension pʳ, r > 0, contains a nontrivial symmetric subcategory.

-- Definition 9.15.3 · p. 318. Definition in prose. A slightly degenerate braided fusion category
-- has symmetric center equivalent to sVec with its signed braiding.

-- Proposition 9.15.4 · p. 318. Statement only. Tensoring with the transparent fermion has no fixed
-- simple isomorphism class. A pointed slightly degenerate category splits as sVec times a
-- nondegenerate pointed category.

-- Corollary 9.15.5 · p. 318. Statement only. A slightly degenerate integral category of dimension
-- greater than two has an odd-dimensional simple outside its symmetric center.

-- Proposition 9.15.6 · p. 318. Statement only. In a slightly degenerate integral braided category,
-- a simple of positive, nontrivial odd prime-power dimension forces a nontrivial Tannakian
-- subcategory.

-- Proposition 9.15.7 · p. 319. Statement only. An integral nondegenerate braided category of
-- dimension pᵃqᵇ with a+b > 0 contains a nontrivial invertible simple.

-- Lemma 9.15.8 · p. 319. Statement only. A slightly degenerate integral braided category of
-- dimension 2ʳqˢ > 2 with odd prime q and exactly two invertible simples has a nontrivial Tannakian
-- subcategory.

-- Theorem 9.15.9 · p. 319. Statement only. The categorical Burnside theorem states that FP dimension
-- pʳqˢ forces a fusion category to be solvable. The checked definition gives the conclusion in terms of
-- the Morita partner and its tower of cyclic extensions.
#check IsSolvableFusion

/-! ### §9.16. Lifting theory -/

-- Theorem 9.16.1 · p. 320. Statement only. A fusion category of nonzero global dimension over k
-- lifts uniquely up to equivalence over a complete Noetherian local domain with residue field k.
-- A characteristic-zero domain gives a lift to characteristic zero, in particular for the
-- Witt-vector construction.

-- Theorem 9.16.2 · p. 321. Statement only. For a finite-dimensional semisimple and cosemisimple
-- Hopf algebra over any field, S² = id and its dimension is nonzero as a scalar of the field.

/-! ### §9.17. Bibliographical notes -/

-- Sources for rigidity, pseudo-unitarity, Deligne classification and lifting theory.

/-! ### §9.18. Other results -/

-- §9.18.1 (p. 322). Isocategorical finite groups have tensor-equivalent representation
-- categories. Retaining the symmetry distinguishes the group up to isomorphism.
-- §9.18.2 (pp. 322–323). The authors ask whether every weakly integral fusion category
-- is weakly group-theoretical and whether every fusion category has the Frobenius property.
-- The quotient in the latter question is required to be an algebraic integer.
#check WeakIntegralityQuestion
#check HasFrobeniusProperty

-- §9.18.3 (p. 323). Cyclotomic traces and the Galois-unit condition on formal codegrees
-- obstruct categorification. The book records the conjecture that only finitely many
-- based rings of any fixed rank admit categorification.
-- §9.18.4 (pp. 323–324). C*-tensor categories admit Hilbert-space realizations in
-- the compact quantum group setting under the fiber-functor hypotheses described there.

end Chapter09

end Books.Etingof_Tensor_Categories
