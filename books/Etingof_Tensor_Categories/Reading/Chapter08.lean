module

import CatLib.Modular.Centralizer

public import CatLib.TensorCategory.Ribbon.RibbonStructures
public import CatLib.FusionCategory.Center.DrinfeldIsomorphism
public import CatLib.TensorCategory.Ribbon.Hierarchy
public import CatLib.CategoryTheory.Monoidal.Duality.DualBraiding
public import CatLib.FusionRing.CharacterOrthogonality
public import CatLib.FusionCategory.Center.RibbonCenter

public import CatLib.TensorCategory.Ribbon.Vafa.Torsion

public import CatLib.TensorCategory.Classification
public import CatLib.TensorCategory.Equivariantization
public import CatLib.Models.Ising
public import CatLib.Modular.Categorification
public import CatLib.TensorCategory.Module.ModuleFunctors
public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix

namespace books.Etingof_Tensor_Categories

open CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ## Chapter 8. Braided categories -/

section Chapter08

open CategoryTheory MonoidalCategory

/-! ### §8.1. Definition of a braided category -/

-- Definition 8.1.1 · p. 195. A natural crossing X ⊗ Y ≅ Y ⊗ X satisfies both hexagons.
#check BraidedCategory.braiding
#check BraidedCategory.hexagon_forward
#check BraidedCategory.hexagon_reverse

-- Definition 8.1.2 · p. 195. The monoidal category together with this crossing is braided.
#check BraidedCategory

-- Remark 8.1.3 · p. 195. One monoidal category can carry inequivalent braidings.

-- Definition 8.1.4 · p. 195. On the same tensor product one can reverse the braiding by using the
-- inverse crossing in the opposite order.
#check reverseBraiding

-- Definition 8.1.7 · p. 196. A strong monoidal functor is braided when it intertwines crossings
-- through its tensor constraints.
#check Functor.Braided

-- Remark 8.1.8 · p. 196. Braidedness is a property of a fixed monoidal functor.
#check Functor.Braided.toMonoidal_injective

-- Proposition 8.1.10 · p. 196. The braid relation for three objects follows from naturality and the
-- hexagons. Mathlib includes the associators explicitly.
#check BraidedCategory.yang_baxter

-- Definition 8.1.12 · p. 197. In a symmetric category crossing twice gives the identity.
#check SymmetricCategory
#check SymmetricCategory.symmetry

/-! ### §8.2. First examples of braided categories and functors -/

-- Example 8.2.1 · p. 197. Swapping the two factors gives symmetric braidings on sets, vector spaces
-- and group representations. Here is the swap on elements for sets.
#check CategoryTheory.braiding_hom_apply

-- Example 8.2.2 · p. 197. For super vector spaces over a field of characteristic different from two
-- the swap on homogeneous inputs of degrees i,j carries the sign (−1)ⁱʲ.

-- Example 8.2.3 · p. 197. A tensor structure on the identity of Vec_G defined by a cocycle μ
-- preserves the ordinary braiding exactly when μ(g,h) = μ(h,g).

-- Example 8.2.4 · p. 197. Braids are tangles whose strands progress monotonically in the vertical
-- coordinate; juxtaposition and crossing define their braided category.

-- Remark 8.2.5 · p. 198. Inserting the crossing of V with itself into successive positions yields
-- the braid group action on V^{⊗n}; for differently labeled strands one gets a pure braid group
-- action.

-- Remark 8.2.6 · p. 198. The braid group is the fundamental group of the unordered configuration
-- space of n distinct points of the plane.

/-! ### §8.3. Quasitriangular Hopf algebras -/

-- Definition 8.3.1 · p. 198. A universal R-matrix is an invertible element of H ⊗ H satisfying (Δ⊗id)R
-- = R₁₃R₂₃, (id⊗Δ)R = R₁₃R₁₂ and Δᵒᵖ(h) = R Δ(h) R⁻¹.
#check QuasitriangularStructure

-- Remark 8.3.2 · p. 198. R satisfies R₁₂R₁₃R₂₃ = R₂₃R₁₃R₁₂, and (R₂₁)⁻¹ realizes the reverse
-- braiding.

-- Definition 8.3.3 · p. 198. Triangularity imposes R₂₁ = R⁻¹.
#check QuasitriangularStructure.IsTriangular

-- Example 8.3.4 · p. 199. A cocommutative Hopf algebra admits the triangular element 1 ⊗ 1.
#check QuasitriangularStructure.ofCocommutative
#check QuasitriangularStructure.ofCocommutative_isTriangular

-- Example 8.3.5 · p. 199. The function Hopf algebra on a nonabelian finite group cannot be
-- quasitriangular since its one-dimensional graded simples need not tensor-commute.

-- Example 8.3.6 · p. 199. For k[C₂] in characteristic different from two, the trivial and super
-- R-matrices yield inequivalent symmetric categories.

-- Example 8.3.7 · p. 199. Sweedler's four-dimensional Hopf algebra has a one-parameter family of
-- triangular structures specializing at zero to the super R-matrix.

-- Proposition 8.3.8 · p. 199. Statement only. The double of finite-dimensional H is quasitriangular
-- with universal R = ∑ hᵢ ⊗ hᵢ*, independent of the basis used to write the canonical tensor.

-- Example 8.3.9 · p. 199. The double of kG has algebra Fun(G) ⋊ kG for conjugation and R = ∑ g ⊗
-- δ_g.

-- Example 8.3.10 · p. 200. For odd-order q, the small quantum group of sl₂ inherits
-- quasitriangularity from the double of the Taft algebra.

-- Remark 8.3.12 · p. 200. The small quantum groups of simple Lie algebras also admit universal
-- R-matrices under the root-of-unity conventions in the text.

-- Proposition 8.3.14 · p. 200. Statement only. Twisting by J transports R to (J₂₁)⁻¹ R J and gives
-- a braided equivalence of representation categories; triangularity is preserved.

-- Example 8.3.16 · p. 200. Twisting the coopposite quasitriangular Hopf algebra by R restores the
-- original pair.

-- Example 8.3.17 · p. 200. A twist J of kG makes its twist triangular with R = (J₂₁)⁻¹ J.

-- Remark 8.3.18 · p. 201. Reconstruction for braided categories equipped with quasi-fiber functors
-- gives the quasi-Hopf versions of these structures.

-- Definition 8.3.19 · p. 201. Definition in prose. The convolution-invertible R-form on H⊗H is
-- multiplicative against each coproduct in the orders displayed on p. 201, and interchanges
-- ordinary with reversed multiplication.

-- Example 8.3.20 · p. 201. For finite-dimensional H the universal R defines a coquasitriangular
-- form on H*; triangularity dualizes to cotriangularity.

-- Example 8.3.21 · p. 201. A commutative Hopf algebra is cotriangular with R-form ε ⊗ ε.

-- Example 8.3.22 · p. 201. A bicharacter on an abelian group extends linearly to a
-- coquasitriangular form on its group algebra. Cotriangularity requires R(g,h)R(h,g) = 1; the word
-- “symmetric” on p. 201 must be read with this condition.

-- Remark 8.3.24 · p. 201. A Hopf 2-cocycle transforms a coquasitriangular form by convolution in
-- the dual of the twist formula.

-- Remark 8.3.26 · p. 202. Type-I quantum group representations have a coboundary structure whose
-- crystal limit still has the cactus commutor.

-- Remark 8.3.28 · p. 203. Pure cactus groups have a geometric realization by fundamental groups of
-- real genus-zero moduli spaces of stable marked curves.

/-! ### §8.4. Pre-metric groups and pointed braided fusion categories -/

-- Definition 8.4.1 · p. 203. A pre-metric form is invariant under inversion and has bicharacter
-- polarization. Metricity asks that the radical of the polarization be trivial.
#check PreMetricForm
#check PreMetricForm.IsMetric

-- Lemma 8.4.2 · p. 204. Statement only. In a pointed braided fusion category, the scalar of the
-- self-braiding of the invertible object of class g defines a quadratic function.

-- Definition 8.4.7 · p. 205. Definition in prose. Abelian degree-three cohomology is pairs
-- (associator,braiding) satisfying the cocycle and hexagon identities modulo abelian coboundaries.

-- Theorem 8.4.9 · p. 205. Statement only. Evaluating a braided cocycle on the diagonal induces an
-- isomorphism from abelian H³(G,kˣ) to the group of quadratic forms.

-- Theorem 8.4.12 · p. 206. Statement only. Up to isomorphism of braided functors, pointed braided
-- fusion categories in characteristic zero are equivalent to pre-metric groups with orthogonal
-- homomorphisms.

/-! ### §8.5. The center as a braided category -/

-- Proposition 8.5.1 · p. 207. The center is braided by evaluating a half-braiding on the other
-- central object. The center in Mathlib uses the outward-facing half-braiding.
#check Center.braidedCategoryCenter

-- Proposition 8.5.3 · p. 207. Statement only. For an indecomposable exact module M of finite tensor
-- C, Z(C*_M) is braided equivalent to Z(C) with reversed braiding.

-- Example 8.5.4 · p. 207. A central G-graded space is a G-equivariant vector bundle on G for
-- conjugation. Simple finite-group examples are labeled by conjugacy classes and irreducibles of
-- their centralizers.

-- Example 8.5.6 · p. 208. For finite-dimensional H, Z(Rep H) is Rep(D(H)) with its canonical
-- braiding. For comodules the corresponding description uses Yetter–Drinfeld modules.

/-! ### §8.6. Factorizable braided tensor categories -/

-- Proposition 8.6.1 · p. 208. Statement only for the combined functor from the Deligne product. The
-- original and reverse braidings furnish fully faithful braided lifts from C and Cʳᵉᵛ to Z(C); together
-- they induce the functor (8.18). The two checked results establish the single-factor lift for any
-- chosen braiding.
#check centerOfBraided_preservesBraiding
#check centerOfBraidedFullyFaithful

-- Definition 8.6.2 · p. 209. Definition in prose. A braided tensor category is factorizable when
-- its canonical functor C ⊠ Cʳᵉᵛ → Z(C) is an equivalence.

-- Proposition 8.6.3 · p. 209. Statement only. The center of a finite tensor category is
-- factorizable.

/-! ### §8.7. Module categories over braided tensor categories -/

-- Proposition 8.7.1 · p. 210. Statement only. Given a module category M, the two ways of moving X
-- past the action yield tensor functors C → C*_M and Cᵒᵖ → C*_M.

-- Remark 8.7.2 · p. 210. A left module category over a braided tensor category has a compatible
-- right action.

/-! ### §8.8. Commutative algebras and central functors -/

-- Definition 8.8.1 · p. 210. Commutativity of a monoid object means multiplication is invariant
-- under its self-braiding.
#check IsCommMonObj

-- Definition 8.8.6 · p. 212. A central structure on F is a braided lift through the center together
-- with a monoidal identification of its underlying functor with F.
#check CentralStructure

-- Remark 8.8.7 · p. 212. The forgetful functor from the center is central via the identity lift.
-- Every braided functor gains a central structure by composing with the lift of 8.6.1.

-- Proposition 8.8.8 · p. 212. Statement only. The right adjoint of a central tensor functor takes
-- the tensor unit to a commutative algebra.

-- Example 8.8.9 · p. 213. For Rep(G) → Vec that algebra is Fun(G); the forgetful functor from the
-- center of twisted graded spaces gives the algebra of functions on G in the center.

-- Proposition 8.8.10 · p. 213. Statement only. For commutative algebra A, the free-module functor X
-- ↦ X ⊗ A is central.

/-! ### §8.9. The Drinfeld morphism -/

-- Lemma 8.9.1 · p. 214. The cup and cap transpose the opposite crossing
-- into the braiding on a dual. Reversing the braiding gives the inverse formula.
#check braiding_dual_mate
#check inverse_braiding_dual_mate

-- Proposition 8.9.3 · p. 214. The double braiding relates the Drinfeld comparison
-- on a tensor product to the tensor of the two comparisons.
#check FusionCenter.drinfeldIso_tensor

-- Definition 8.9.4 · p. 215. The Drinfeld morphism to the double dual inserts a coevaluation,
-- braids, then evaluates.
#check drinfeldIso_hom

-- Proposition 8.9.5 · p. 215. Statement only. For R = ∑ aᵢ ⊗ bᵢ, u = ∑ S(bᵢ)aᵢ implements S² by
-- conjugation; u⁻¹ = ∑ bᵢ S²(aᵢ), Δ(u) = (u⊗u)(R₂₁R)⁻¹ and uS(u) is central. The grouplike u⁻¹S(u)
-- implements S⁴ by inverse conjugation.

-- Corollary 8.9.7 · p. 215. Statement only. For a finite-dimensional Hopf algebra, S⁴ acts by
-- conjugation with the distinguished grouplike and the two winding actions of the distinguished
-- character, as in Radford's formula on p. 215.

-- Corollary 8.9.9 · p. 215. Statement only. The antipode order divides four times the dimension of
-- a finite-dimensional Hopf algebra.

-- Remark 8.9.10 · p. 216. The book records as open whether twice the dimension suffices for every
-- finite-dimensional Hopf algebra.
#check AntipodeTwiceDimensionQuestion

-- Corollary 8.9.11 · p. 216. Statement only. A finite-dimensional semisimple Hopf algebra in
-- characteristic zero is cosemisimple.

/-! ### §8.10. Ribbon monoidal categories -/

-- Definition 8.10.1 · p. 216. A twist balances the double braiding; a ribbon twist additionally
-- commutes with duality.
#check BraidingTwist
#check BalancedCategory.twist
#check RibbonStructure
#check RibbonCategory.ribbon

-- Example 8.10.2 · p. 216. For the double of a finite group the twist acts by u⁻¹. In the type-I
-- quantum sl₂ example the twist eigenvalue is q raised to N(N+2)/2.

-- Remark 8.10.3 · p. 216. Framed oriented tangles give the geometric interpretation of the twist
-- and its compatibility with duality.

-- Remark 8.10.4 · p. 217. The ribbon identity in pointed categories recovers the polarization law
-- for the quadratic function of a pre-metric group.

-- Lemma 8.10.5 · p. 217. Withdrawn in the official errata. In symmetric Rep(G) in characteristic
-- p, the indicated scalar can vanish on a simple of dimension divisible by p. Proposition 8.10.6
-- uses the duality identities directly.

-- Proposition 8.10.6 · p. 217. The Drinfeld map is a natural isomorphism from the identity to the
-- double dual in any braided category with right duals. Evaluation identifies its components and
-- proves their naturality.
#check drinfeldIso
#check drinfeldIso_hom
#check FusionCenter.drinfeldNatIso

-- Theorem 8.10.7 · p. 218. Statement only. For distinguished D, moving D* past the double right
-- dual and evaluating D ⊗ D* in Radford's δ_X gives the same comparison as the two Drinfeld
-- isomorphisms in (8.36).

-- Corollary 8.10.8 · p. 219. Statement only. The distinguished invertible object of a finite
-- braided tensor category centralizes every object.

-- Remark 8.10.9 · p. 219. The centrality of the tensor functor C ⊠ Cᵒᵖ → C gives a second proof
-- that the distinguished invertible is transparent.

-- Proposition 8.10.10 · p. 219. Statement only. A factorizable finite tensor category is
-- unimodular.

-- Remark 8.10.11 · p. 220. The proof on p. 219 obtains unimodularity from centralization of the
-- distinguished object and full faithfulness of the center factorization.

-- Proposition 8.10.12 · p. 220. The pivot associated to a twist on a braided fusion
-- category is spherical exactly when that twist respects duality.
#check BraidingTwist.toPivotal
#check BraidingTwist.isSpherical_iff_isRibbon
#check RibbonStructure.isTraceSpherical

-- Remark 8.10.13 · p. 220. Ribbon dimensions take values in the base field; the Frobenius–Perron
-- dimensions take values in the reals.

-- Proposition 8.10.14 · p. 220. Closing the twisted crossing in (8.41)
-- computes the dimension of an object for the associated pivotal structure.
#check RibbonStructure.pivotalDimension_eq_closure
#check RibbonCategory.trace_eq

-- Remark 8.10.16 · p. 221. When ribbon structures exist, they form a torsor under tensor
-- automorphisms of the identity whose square is the identity on every object. In a fusion
-- category it suffices to test simple objects.
#check RibbonStructure.ribbonTorsor
#check RibbonStructure.selfInverse_iff_square
#check RibbonStructure.selfInverse_iff_on_simples

/-! ### §8.11. Ribbon Hopf algebras -/

-- Definition 8.11.1 · p. 221. A ribbon element v is central and invertible with S(v) = v and Δ(v) =
-- (v⊗v)(R₂₁R)⁻¹.
#check QuasitriangularStructure.RibbonElement

-- Proposition 8.11.2 · p. 221. Statement only. Ribbon elements give precisely the ribbon structures
-- on representations compatible with the chosen R-matrix. With the coproduct identity of 8.11.1 and
-- balancing convention (8.32), the twist acts by v⁻¹.

-- Example 8.11.3 · p. 221. Part (i): for every triangular Hopf algebra, v = 1 satisfies all the
-- ribbon-element axioms. Part (ii), identifying the Drinfeld element of the double of a finite group as
-- a ribbon element, is statement only.
#check QuasitriangularStructure.ribbonOne

/-! ### §8.12. Characterization of Morita equivalence -/

-- Lemma 8.12.1 · p. 221. Statement only. For the right adjoint I_C of the center forgetful functor,
-- I_C(X) represents the Z(C)-internal Hom [1,X].

-- Lemma 8.12.2 · p. 222. Statement only. A = I_C(1) is a commutative algebra in Z(C); I_C
-- identifies C with right A-modules there, and this equivalence respects the relative tensor
-- structure.

-- Theorem 8.12.3 · p. 222. Statement only. Two finite tensor categories are categorically Morita
-- equivalent exactly when their centers are braided equivalent over k. For the reverse implication
-- the errata cite Ostrik–Utiralova, Corollary 5.14. Restricting an exact module action to one
-- tensor factor can lose exactness.
#check AreCategoricallyMoritaEquivalent
#check HaveEquivalentCenters

/-! ### §8.13. The S-matrix of a pre-modular category -/

-- Definition 8.13.1 · p. 224. A pre-modular category is a fusion category carrying a braiding and
-- ribbon structure. Its spherical pivot is induced by the twist and the Drinfeld isomorphism.
#check PremodularCategory
#check PremodularCategory.toSphericalFusionCategory

-- Definition 8.13.2 · p. 224. Its S-matrix takes the scalar trace of the double braiding on each
-- pair of simple representatives.
#check RibbonStructure.sMatrix

-- Remark 8.13.3 · p. 224. S is symmetric, unchanged by dualizing both simple labels, and its unit
-- row is the vector of dimensions.

-- Definition 8.13.4 · p. 224. Modularity asks for a nonzero determinant of the unnormalized
-- S-matrix over the base field. The category carries the ribbon structure used for these traces.
#check RibbonStructure.IsModular
#check ModularFusionCategory.modular
#check ModularFusionCategory.isUnit_sMatrix

-- Example 8.13.5 · p. 224. For a pointed category the S-entry is the polarized bicharacter. The
-- symmetry of this formula is checked below; nondegeneracy of the form is equivalent to modularity.
#check PreMetricForm.pointedS
#check PreMetricForm.pointedS_comm

-- Example 8.13.6 · p. 224. For Z(Vec_G) the entries are character sums over commuting elements in
-- the conjugacy classes labeling the two simples.

-- Proposition 8.13.8 · p. 225. Statement only. The balancing formula reads θ_X θ_Y s_XY = ∑_Z
-- N_XY^Z θ_Z dim(Z).

-- Remark 8.13.9 · p. 225. The relation between twists and S can be used to recover S from the
-- fusion rules and the twist eigenvalues.

-- Proposition 8.13.10 · p. 225. Statement only. For simple X,Y,Z, s_XY s_XZ = dim(X) ∑_W N_YZ^W
-- s_XW.

-- Proposition 8.13.11 · p. 226. Statement only. Each normalized row Y ↦ s_XY/dim(X) is a character
-- of the Grothendieck ring with algebraic-integer values.

-- Remark 8.13.12 · p. 226. The partial double-braiding trace extends the character construction to
-- ribbon categories even when the pivotal dimension can vanish.

/-! ### §8.14. Modular categories -/

-- Lemma 8.14.1 · p. 227. Distinct ring characters are orthogonal for the
-- pairing obtained by summing over basis elements and their duals.
#check BasedRingData.character_orthogonality

-- Proposition 8.14.2 · p. 227. Statement only. For modular C, S² = dim(C)E, where E is the
-- permutation matrix for dualizing simples.

-- Remark 8.14.3 · p. 227. Invertibility of S thus forces dim(C) ≠ 0.

-- Corollary 8.14.4 · p. 227. Statement only. Verlinde's formula computes dim(C) N_YZ^W as ∑_X s_XY
-- s_XZ s_{X,W*}/dim(X).

-- Corollary 8.14.5 · p. 228. Statement only. Conjugation by the S-matrix simultaneously
-- diagonalizes the fusion matrices.

-- Proposition 8.14.6 · p. 228. Statement only. For each simple X in a modular category,
-- dim(C)/dim(X)² is an algebraic integer.

-- Theorem 8.14.7 · p. 228. Statement only. The S-entries of a modular category all belong to one
-- cyclotomic field.

/-! ### §8.15. Gauss sums and the central charge -/

-- Definition 8.15.1 · p. 229. Weight the squared simple dimensions by θ_X or its inverse, and sum
-- over all simple classes to obtain the positive or negative Gauss sum.
#check modularGaussSum

-- Example 8.15.2 · p. 229. For C(G,q), twists are q(g) and every simple has dimension one, giving
-- the group Gauss sums. The positive case is checked here.
#check PreMetricForm.pointedGaussSum

-- Lemma 8.15.3 · p. 229. Statement only. The sum ∑_X θ_X dim(X)s_XY equals dim(Y) θ_Y⁻¹ τ⁺.

-- Proposition 8.15.4 · p. 230. Statement only. For modular C the positive and negative Gauss sums
-- multiply to dim(C).

-- Corollary 8.15.5 · p. 230. Statement only. In a modular category ∑_X θ_X⁻¹ dim(X)s_XY = dim(Y)
-- θ_Y τ⁻.

/-! ### §8.16. Representation of the modular group -/

-- Theorem 8.16.1 · p. 231. Statement only. With T the inverse-twist matrix, (ST)³ = τ⁻ S² and S⁴ =
-- dim(C)² id; the normalized matrices give a projective SL₂(ℤ)-representation.

-- Remark 8.16.2 · p. 231. Dividing S by a square root of dim(C) gives s⁴ = 1 and (st)³ = ξ(C)⁻¹s².

-- Remark 8.16.3 · p. 231. The modular representation factors projectively through SL₂(ℤ/Nℤ) for a
-- suitable N.

-- Remark 8.16.4 · p. 231. The torus mapping class group is SL₂(ℤ); modular functors extend the
-- construction to higher genus.

/-! ### §8.17. Modular data -/

-- Definition 8.17.1 · p. 232. A modular datum consists of normalized symmetric S and twists T on a
-- finite pointed label set. Its normalized rows form a based ring, dimensions are invariant under
-- duality, and (ST)³ is a nonzero scalar times S² which commutes with T, with T₀ = 1.
#check ModularDatum
#check ModularDatum.vacuum_basis

-- Proposition 8.17.2 · p. 232. Statement only. A modular category gives a modular datum on its
-- simples with T_X = θ_X⁻¹.

-- Definition 8.17.3 · p. 232. A categorification is a realization of the datum's based ring by a
-- modular category matching the specified S and inverse twists.
#check ModularDatum.Categorification
#check ModularDatum.Categorification.modularFusionCategory

-- Theorem 8.17.4 · p. 232. Statement only. For D = ∑ dᵢ², D ≠ 0 and S² = DE. The character values
-- and D/dᵢ² are algebraic integers, dimensions are totally real, D−1 is totally nonnegative, and
-- normalized S is totally unitary.

/-! ### §8.18. The Anderson-Moore-Vafa property and Verlinde categories -/

-- Theorem 8.18.1 · p. 233. The four-label equations relate powers of the twists
-- through the three ways to couple the simple objects.
#check Vafa.category_equations

-- Corollary 8.18.2 · p. 234. Each simple twist has finite order. The quantitative
-- divisibility bound and the bound on the normalized Gauss sum are further conclusions.
#check Vafa.simpleTwist_isOfFinOrder

-- Corollary 8.18.3 · p. 234. Statement only. The multiplicative central charge of a modular
-- category is a root of unity.

-- Example 8.18.4 · p. 234. For the Ising rules 1,χ,X with X² = 1+χ, S has rows (1,1,√2), (1,1,−√2),
-- (√2,−√2,0); the fermion's twist is −1.
#check Ising.ribbon
#check Ising.dimension_spin
#check Ising.twist_fermion
#check Ising.sMatrix_eq
#check Ising.S_eq_braiding_sum
#check Ising.S_squared
#check Ising.modular

-- Example 8.18.5 · p. 235. The simply laced Verlinde formulas use q = exp(πi/ℓ) and compatible
-- fractional powers. The level alcove indexes the simples, and the Weyl sum gives S.

-- Remark 8.18.10 · p. 237. The section gives references for the related positive-characteristic
-- Verlinde construction.

/-! ### §8.19. A non-spherical generalization of the S-matrix -/

-- Definition 8.19.1 · p. 237. Definition in prose. Normalize the mixed left-right partial trace of
-- double braiding by d⁻(X)d⁺(Y). The result S̃ is independent of the chosen isomorphisms with
-- double duals.

-- Definition 8.19.2 · p. 237. Definition in prose. A braided fusion category is nondegenerate if S̃
-- is invertible.

-- Remark 8.19.3 · p. 238. For a pre-modular category, normalizing S by the simple dimensions
-- preserves invertibility.

-- Remark 8.19.4 · p. 238. A pivotal structure identifies the coefficients T of (8.70) with
-- ordinary fusion multiplicities.

-- Lemma 8.19.5 · p. 238. Statement only. Pointwise products of normalized S̃ entries satisfy s̃_XY
-- s̃_XZ = ∑_W Ñ_YZ^W s̃_XW.

/-! ### §8.20. Centralizers and non-degeneracy -/

-- Definition 8.20.1 · p. 239. Centralizing means that crossing there and back gives the identity.
-- The full subcategory D′ tests this condition against every object of D.
#check Centralizes
#check Centralizes.symm
#check braidedCentralizer
#check le_braidedCentralizer_iff
#check Centralizes.of_mono_right
#check Centralizes.of_epi_right

-- Lemma 8.20.3 · p. 239. Statement only. Averaging a natural family β_U of automorphisms of U ⊗ V
-- over simples of D, with partial traces and d⁺ weights as in (8.74), gives H_U = id_U ⊗ H₁.

-- Remark 8.20.4 · p. 240. For graded spaces the averaging identity expresses invariance of counting
-- measure under translation.

-- Proposition 8.20.5 · p. 240. Statement only. A simple V is in D′ exactly when s̃_YV = 1 for every
-- simple Y in D; outside D′ its column and row sums over D weighted by |Y|² both vanish.
-- The forward implication for the unnormalized S-matrix gives S(Y,V) = d(Y)d(V).
#check RibbonStructure.sMatrix_of_centralizes

-- Example 8.20.6 · p. 241. In a pointed category, the centralizer of the subcategory indexed by H
-- is indexed by the orthogonal complement of H under the bicharacter.

-- Theorem 8.20.7 · p. 241. Statement only. The rank of S̃ restricted to the D rows counts D′-module
-- components of C. Thus C is nondegenerate precisely when C′ is Vec.

-- For the modular implication, testing against all simple representatives picks out the unit.
#check ModularFusionCategory.centralizes_simples_iff

-- Lemma 8.20.8 · p. 242. Statement only. In a fixed D′-module component the column functions h_Y on
-- simples of D agree.

-- Lemma 8.20.9 · p. 242. Statement only. Two such functions have vanishing D-inner product exactly
-- for labels in different D′-module components.

-- Corollary 8.20.10 · p. 243. Statement only. A fusion subcategory D is nondegenerate precisely
-- when its intersection with its ambient centralizer is Vec.

-- Corollary 8.20.11 · p. 243. Statement only. For nondegenerate C, the number of D′-module
-- components equals the rank of D.

-- Proposition 8.20.12 · p. 243. Statement only. For braided fusion categories, invertibility of S̃,
-- triviality of the symmetric center and factorizability are equivalent.

-- Corollary 8.20.13 · p. 243. Statement only. The Drinfeld center of a fusion category is
-- nondegenerate under the chapter's characteristic-zero hypothesis.

-- Corollary 8.20.14 · p. 243. The center of a spherical fusion category is modular.
-- The canonical ribbon structure is constructed here.
#check FusionCenter.ribbonCenterOfSpherical

-- Example 8.20.15 · p. 243. The quantum double of a complex semisimple Hopf algebra has modular
-- representation category.

-- Proposition 8.20.16 · p. 244. Statement only. For nondegenerate braided fusion C over an
-- algebraically closed field of any characteristic, dim(C) ≠ 0 and ∑_X |X|² s̃_XY s̃_{X*,Z} =
-- dim(C) δ_YZ.

-- Corollary 8.20.17 · p. 244. Statement only. Semisimplicity and cosemisimplicity of H imply Tr(S²)
-- ≠ 0 in any characteristic.

-- Remark 8.20.18 · p. 244. For integrals normalized by λ(I) = 1, Tr(S²) is ε(I)λ(1). Here I belongs
-- to H and λ belongs to H*.

/-! ### §8.21. Dimensions of centralizers -/

-- Theorem 8.21.1 · p. 244. Statement only. Centralizer dimensions satisfy dim(B∩D′)dim(D) =
-- dim(D∩B′)dim(B). A subcategory D containing C′ equals its double centralizer.

-- Corollary 8.21.2 · p. 245. Statement only. For any fusion subcategory D, its double centralizer
-- equals the join of D and the symmetric center C′.

-- Corollary 8.21.3 · p. 245. Statement only. In braided fusion C, dim(A)dim(B) = dim(A∨B)dim(A∩B).

-- Theorem 8.21.4 · p. 245. Statement only. If K is nondegenerate then K ⊠ K′ → C is a braided
-- equivalence; K′ is nondegenerate precisely when C is.

-- Theorem 8.21.5 · p. 246. Statement only. The centralizer dimension formula for Frobenius–Perron
-- dimensions is FPdim(D)FPdim(D′) = FPdim(C)FPdim(D∩C′).

-- Lemma 8.21.6 · p. 246. Statement only. Subcategories of a braided fusion category satisfy
-- FPdim(A)FPdim(B) = FPdim(A∨B)FPdim(A∩B).

-- Corollary 8.21.7 · p. 247. Statement only. In the nondegenerate case FPdim(D)FPdim(D′) =
-- FPdim(C).

/-! ### §8.22. Projective centralizers -/

-- Lemma 8.22.1 · p. 247. Statement only. Fix X. Objects crossing twice with X by scalar λ multiply
-- in degree λμ and dualize into degree λ⁻¹; their additive closure forms a fusion subcategory.

-- Remark 8.22.2 · p. 247. These scalar sectors grade the subcategory by kˣ.

-- Definition 8.22.3 · p. 247. For simple objects the double braiding must be a nonzero scalar. For
-- arbitrary objects this condition is tested separately on pairs of simple constituents.
#check HasScalarDoubleBraiding
#check ProjectivelyCentralizes

-- Definition 8.22.4 · p. 247. The projective centralizer tests each object against every object of
-- the chosen full subcategory.
#check projectiveCentralizer

-- Proposition 8.22.5 · p. 248. Statement only. For simples X,Y, projective centralization is
-- equivalent both to X centralizing Y⊗Y* and to X⊗X* centralizing Y.

-- Proposition 8.22.6 · p. 248. Statement only. The projective centralizer of K is both (K_ad)′ and
-- (K′)ᶜᵒ.

-- Corollary 8.22.7 · p. 248. Statement only. (K′)_ad is contained in (Kᶜᵒ)′, with equality for
-- nondegenerate C.

-- Corollary 8.22.8 · p. 248. Statement only. For nondegenerate C, the pointed and adjoint
-- subcategories are mutual centralizers.

-- Lemma 8.22.9 · p. 249. Statement only. The double braiding gives a homomorphism from the group of
-- invertible simple classes to tensor automorphisms of the identity, an isomorphism for
-- nondegenerate C.

/-! ### §8.23. De-equivariantization -/

-- Proposition 8.23.1 · p. 249. Statement only. A G-action on C gives a canonical braided lift of
-- Rep(G) → Cᴳ into Z(Cᴳ); forgetting to C takes the embedded representations into the trivial
-- subcategory Vec.

-- Remark 8.23.2 · p. 250. The resulting symmetric fiber functor on Rep(G) is isomorphic to the
-- usual forgetful functor.

-- Theorem 8.23.3 · p. 250. Statement only. A braided lift of Rep(G) into Z(D) that remains fully
-- faithful in D exhibits D as an equivariantization of a fusion category by G.

-- Definition 8.23.4 · p. 250. Definition in prose. The recovered fusion category D_G is the
-- de-equivariantization.

-- Remark 8.23.5 · p. 250. With their action and central embedding data included, equivariantization
-- and de-equivariantization are mutually inverse up to equivalence.

-- Definition 8.23.6 · p. 251. A braided action preserves the braiding in each degree. Its equivariant
-- objects inherit a braiding and the forgetful functor preserves it. The centralizer assertion about
-- the image of Rep(G) remains unproved here.
#check IsBraidedGroupAction
#check IsBraidedGroupAction.braidedFunctor
#check EquivariantObject.braidingIso

-- Example 8.23.7 · p. 251. A quadratic form descends along G → G/H if H is isotropic and in the
-- radical of the polarized pairing.

-- Proposition 8.23.8 · p. 251. Statement only. If Rep(G) embeds braided fully faithfully in D′, the
-- braiding descends to relative tensor products in D_G.

-- Example 8.23.10 · p. 252. For a pointed pre-metric group the quotient by an isotropic subgroup of
-- the radical models this braided de-equivariantization.

-- Proposition 8.23.11 · p. 252. Statement only. A faithfully G-graded C supplies a Tannakian E =
-- Rep(G) in Z(C) such that (E′)_G is braided equivalent to the center of the neutral component.

-- Corollary 8.23.12 · p. 253. Statement only. A faithful G-grading gives dim Z(C) = |G|² dim Z(C₁).

-- Corollary 8.23.13 · p. 253. Statement only. Equivariantization gives dim Z(Cᴳ) = |G|² dim Z(C).

/-! ### §8.24. Braided G-crossed categories -/

-- Definition 8.24.1 · p. 253. Definition in prose. A G-crossed braiding uses a grading, a
-- conjugation-compatible G-action and isomorphisms X ⊗ Y ≅ T_g(Y) ⊗ X for homogeneous X of degree
-- g, satisfying equivariance and both crossed hexagons.

-- Remark 8.24.2 · p. 254. The neutral component is braided and G acts there by braided
-- equivalences.

-- Theorem 8.24.3 · p. 255. Statement only. Equivariantization identifies braided G-crossed fusion
-- categories with braided fusion categories equipped with a Tannakian Rep(G) subcategory, up to the
-- specified equivalences.

-- Remark 8.24.4 · p. 256. The equivariantization is nondegenerate exactly when the neutral
-- component is nondegenerate and the grading faithful.

/-! ### §8.25. Braided Hopf algebras, Nichols algebras, pointed Hopf algebras -/

-- Example 8.25.2 · p. 257. Over kG, Yetter–Drinfeld modules are G-graded G-modules with
-- conjugation-equivariant grading, giving the explicit coproduct of the bosonization on p. 257.

-- Theorem 8.25.3 · p. 257. Statement only. A Hopf inclusion K → A with a Hopf retraction exhibits A as
-- a biproduct B # K, where its coinvariant part B is a braided Hopf algebra in Yetter–Drinfeld modules.
-- Mathlib supplies the ambient notion of braided Hopf object.
#check HopfObj

-- Proposition 8.25.5 · p. 258. Statement only. The coradically graded algebra of a pointed Hopf
-- algebra is B # kG for the group G of grouplikes and a graded braided Hopf algebra B.

-- Remark 8.25.8 · p. 258. Tensoring the factors of the canonical algebra may fail to preserve its
-- internal commutativity because the tensor functor need not be braided.

-- Proposition 8.25.9 · p. 259. Statement only. The tensor Hopf algebra on V has a largest graded
-- Hopf ideal contained in degrees at least two.

-- Remark 8.25.10 · p. 259. This largest ideal can be zero.

-- Definition 8.25.11 · p. 259. Definition in prose. The Nichols algebra B(V) is the quotient by
-- that largest ideal; equivalently it is the smallest such graded braided Hopf algebra generated by
-- V in degree one.

-- Example 8.25.16 · p. 260. For diagonal Cartan data the finite-type criterion uses the
-- root-of-unity hypotheses and −n < aᵢⱼ for i ≠ j, so the braiding determines the off-diagonal
-- entries.

/-! ### §8.26. Bibliographical notes -/

-- Historical sources for braided structures, centralizers and modular data.

/-! ### §8.27. Other results -/

-- §8.27.1 (pp. 262–263) gives the Witt relation by requiring one category times the reverse
-- of the other to be a Drinfeld center. Completely anisotropic categories represent Witt classes.
-- §8.27.2 (pp. 263–264) identifies the Brauer–Picard group with braided autoequivalences of the
-- center; pointed examples yield orthogonal groups. §8.27.3 (pp. 264–265) obtains the core
-- by de-equivariantizing a maximal Tannakian subcategory's centralizer.
-- §8.27.4 (pp. 265–266) describes group extensions by homotopy classes of maps into the
-- Brauer–Picard classifying space, with obstruction and torsor descriptions of the data.
-- §8.27.5 (p. 266) discusses categorification of representation rings and Verlinde algebras.
-- §8.27.6 (pp. 266–268) describes the modular representation categories of suitable vertex
-- operator algebras. §8.27.7 (pp. 268–270) identifies the monodromy of the
-- Knizhnik–Zamolodchikov equations with the braid action from quantum groups.
-- §8.27.8 (p. 270) records the property F conjecture: braid group images on every tensor
-- power of every object are finite exactly when the category is weakly integral.
-- §8.27.9 (pp. 270–272) extends ribbon link invariants to modular functors and 3-manifold
-- invariants. §8.27.10 (p. 272) gives the congruence subgroup theorem for the modular
-- representation and the finiteness of modular categories of fixed rank.
-- §8.27.11 (pp. 272–273) describes modular invariants via matrices commuting with the modular
-- representation. §8.27.12 (pp. 273–274) relates modular categories to character sheaves.
-- §8.27.13 (p. 274) discusses braid statistics of anyons. §8.27.14 (p. 274) relates
-- classification of pointed finite tensor categories to basic quasi-Hopf algebras up to twist.

end Chapter08

end books.Etingof_Tensor_Categories
