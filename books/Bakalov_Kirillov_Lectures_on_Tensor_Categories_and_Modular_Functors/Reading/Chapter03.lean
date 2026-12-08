module

public import CatLib.Modular.HopfLink
public import CatLib.TensorCategory.Ribbon.Hierarchy
import CatLib.RepresentationTheory.DoubleCharacters
public import CatLib.LinearAlgebra.MonomialRelations
public import CatLib.Modular.SlTwo.LevelTwo
public import CatLib.TensorCategory.Ribbon.NegligibleMorphisms
public import CatLib.Modular.Verlinde
import CatLib.Models.FiniteGroupRepresentations
import CatLib.Models.Ising
import Mathlib.Algebra.Group.AddChar
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-! # Chapter 3. Modular Tensor Categories -/

namespace books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors

open CatLib.ModularDatum CatLib.RepresentationTheory
open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib
section Chapter03

/-! ## 3.1. Modular tensor categories -/

-- (3.1.1–3) · pp. 47–48. The first loop of BK's Hopf link is dualized relative to
-- EGNO's parallel-strand trace. Thus s̃ᵢⱼ = S_EGNO(i*,j). Expanding the balancing identity,
-- s̃ᵢⱼ = ∑ₖ Nᵢ*ⱼᵏ θₖdₖ/(θᵢθⱼ). It is symmetric, unchanged by dualizing both colors,
-- and s̃ᵢ₀=dᵢ. A based-ring dual label in EGNO requires the split finite fusion assumptions.
#check hopfLinkMatrix
#check RibbonStructure.sMatrix

-- Definition 3.1.1 · p. 48. The simple-label set is finite and s̃ is invertible.
-- Row permutation leaves this test unchanged. EGNO's Ising category is a checked example.
#check ModularTensorCategory
#check RibbonStructure.IsModular
#check hopfLinkMatrix_isUnit_iff
#check Ising.modular

-- Reversing BK's first loop replaces i by its dual in the parallel-strand S-matrix.
example (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [M : ModularTensorCategory k C] (i j : SimpleClass C) :
    hopfLinkMatrix k M.ribbon i j = M.ribbon.sMatrix k (fusionDualClass k i) j := rfl

-- Remark 3.1.2 · p. 48. A symmetric braiding gives s̃ᵢⱼ=dᵢdⱼ, a rank-one matrix.
-- Hence a symmetric category with at least two simple classes fails the modularity test.

-- Remarks 3.1.3 and (3.1.4) · p. 48. The book assumes split semisimplicity. The torus
-- mapping class group motivates “modular”; higher genera recur in Chapter 4. An
-- uncolored closed strand means the sum over colors j with coefficients dⱼ.

-- Lemma 3.1.4 · pp. 48–49. Statement only. A j-loop encircling a simple i-strand
-- evaluates to (s̃ᵢⱼ/dᵢ) id. Closing both sides and using End(Vᵢ)=k determines the scalar.

-- Lemma 3.1.5 · p. 49. Statement only for the encircling identities. With p±=∑ θⱼ^±¹dⱼ²,
-- the ±1-twisted, dimension-weighted loop around Vᵢ acts by p±θᵢ^∓¹ (matching crossing).
#check modularGaussSum

-- Corollary 3.1.6 · p. 50. Statement only. The same positive-twist loop around Vᵢ⊗Vₖ
-- evaluates to p⁺ times its inverse twist, i.e. inverse twists on both factors and
-- the inverse double crossing.

-- Theorem 3.1.7 · pp. 50–51. t=diag(θᵢ), cᵢⱼ=δᵢ,ⱼ*. Then (s̃t)³=p⁺s̃²,
-- (s̃t⁻¹)³=p⁻s̃²c, c²=1, and c commutes with s̃ and t. If s̃ is invertible, s̃²=p⁺p⁻c.
-- Statement only for deriving these identities from a ribbon category. For EGNO modular
-- data the inverse-entry identity gives the dual-row orthogonality; Ising.S_squared
-- checks the square directly in one category with self-dual labels.
#check inverseEntry_eq_dual
#check Ising.S_squared

-- Corollary 3.1.8 and (3.1.15–18) · pp. 51–52. Statement only in general.
-- p⁺,p⁻ ≠ 0. Choose compatible D²=p⁺p⁻ and ζ⁶=p⁺/p⁻. For s=s̃/D, s²=c,
-- s⁴=1 and (st)³=ζ³s², giving the projective modular action.

-- Remark 3.1.9 · p. 52. Dividing t by ζ lifts these relations to the ordinary
-- SL₂(ℤ) presentation, after extension of the scalar field when necessary.
-- Remark 3.1.10 · p. 52. Statement only. For a Hermitian MTC over ℂ the normalized
-- s and t are unitary.

-- Corollary 3.1.11 · p. 52. Statement only. The dimension-weighted loop about a simple
-- i-strand gives D²δᵢ₀ id. A free such loop gives D²=∑ dᵢ². Encircling oppositely
-- directed i,j strands gives zero unless i=j; then it is D²/dᵢ times cup after cap.
-- In particular D=1/s₀₀.
#check globalDimension_mul_inverseVacuum

-- Theorem 3.1.12 · p. 53. Statement only for the full ribbon-category construction.
-- Evaluating a loop colored by xⱼ on a simple i-strand sends the fusion algebra
-- K₀(C)⊗k isomorphically to functions I→k. Its value is sⱼᵢ/s₀ᵢ; multiplication on
-- functions is pointwise. EGNO realizes the normalized rows as an integral ring basis.
#check ModularDatum.basis_apply
#check normalizedFusionCharacter

-- Proposition 3.1.13 · p. 54. For (Nᵢ)ₐᵦ=Nᵢᵦᵃ, conjugation by s diagonalizes Nᵢ,
-- with diagonal entries sᵢₐ/s₀ₐ. In the simple basis s exchanges fusion multiplication
-- and convolution xᵢ*xⱼ=δᵢⱼxᵢ/s₀ᵢ. The check proves the matrix identity for modular data.
#check fusionMatrix_conjugation

-- Theorem 3.1.14 · p. 54. Verlinde's sum ∑ᵣ sᵢᵣsⱼᵣsₖ*ᵣ/s₀ᵣ gives Nᵢⱼᵏ.
-- Both normalizations are checked for EGNO's modular datum. Simultaneous dualization
-- in the entries amounts to reindexing the summation by r ↦ r*.
#check verlinde
#check verlinde_normalized

-- Definition 3.1.15 · pp. 54–55. H=⊕ᵢ Vᵢ⊗Vᵢ*, dim H=D². The blocks Sᵢⱼ are
-- the open Hopf-link diagrams (3.1.32) weighted by dᵢ/D; T acts diagonally by
-- θⱼ⊗id. C connects the j-summand to j* by (3.1.34), including the negative twist.
#check handleObject

-- Theorem 3.1.16 · pp. 55–57. Statement only. On H, S²=C, C²=S⁴=θ_H⁻¹ and
-- (ST)³=ζ³ S². The assertion “central in End H” on p. 55 needs restriction:
-- C commutes with S and T. On Hom(𝟙,H), C permutes dual labels, so need not commute
-- with arbitrary endomorphisms of H (e.g. the projector to one of two dual summands).
#check offDiagonal_zero_of_commute_projection

-- Theorem 3.1.17 · p. 57. Statement only. Postcomposition on Hom(U,H), U simple,
-- gives Sᵤ⁴=θᵤ⁻¹ id, Sᵤ²Tᵤ=TᵤSᵤ² and (SᵤTᵤ)³=ζ³Sᵤ², hence a projective action.
-- Example 3.1.18 · p. 57. For U=𝟙 there is one coevaluation basis vector per simple;
-- S and T on this basis are the normalized s and diagonal t from (3.1.16) and (3.1.8).
#check tensorRightHomEquiv

-- Theorem 3.1.19 (Vafa) · pp. 57–58. Statement only for the derivation of the exponent
-- matrix from the lantern relation and for the general categorical torsion result.
-- All twists θᵢ and the anomaly ζ are roots of unity. The following proves the arithmetic
-- step: a nonsingular integral system of monomial relations forces torsion.
#check torsion_of_monomial_relations

-- Remark 3.1.20 · pp. 58–59. Over ℂ write θᵢ=exp(2πiΔᵢ), ζ=exp(2πic/24).
-- Torsion implies rational conformal dimensions Δᵢ and rational central charge c.

-- Theorem 3.1.21 · p. 59. Each s̃ᵢⱼ/dⱼ is an algebraic integer. EGNO's abstract
-- modular datum supplies a finite integral row ring, so each of its evaluation
-- characters has integral values over ℤ.
#check normalizedEntry_isIntegral

/-! ## 3.2. Example: Quantum double of a finite group -/

-- pp. 59–60. k[G] has group-like basis G; its finite dual kᴳ has orthogonal
-- idempotents δ_g. The double is kᴳ ⋊ k[G] for conjugation, with
-- (δ_g⊗x)(δ_h⊗y) = δ_{g,xhx⁻¹}(δ_g⊗xy) and R=∑ (δ_g⊗1)⊗(1⊗g).
-- A module is a G-graded representation with xV_g ⊆ V_{xgx⁻¹}. Induce an
-- irreducible Z(g)-summand in one fiber to its conjugacy orbit. On p. 60 a
-- cyclic centralizer module need not itself be irreducible; first take a simple summand.
#check MonoidAlgebra.instHopfAlgebra
#check FiniteGroupRepresentations.semisimple

-- (3.2.5–6) · p. 61. The proof uses character orthogonality in each centralizer and
-- |[g]|=|G|/|Z(g)|. Work over a splitting field of characteristic zero for these labels
-- and the scalar character formulas.
#check FDRep.char_orthonormal
#check Subgroup.index_centralizer_eq_ncard

-- Theorem 3.2.1 · pp. 61–62. Statement only. The double is modular with simples
-- ([g],π) where π is irreducible over Z(g). Duality sends (g,π) to (g⁻¹,π*).
-- The twist is χπ(g)/χπ(1); p⁺=p⁻=|G|. Its normalized s-entry at (g,π),(g′,τ) is
-- ∑ₓ χπ(xg′⁻¹x⁻¹)χτ(x⁻¹g⁻¹x) / (|Z(g)||Z(g′)|), over x with xg′x⁻¹ ∈ Z(g).
#check doubleCharacterEntry
#check FDRep.char_dual
-- For abelian G all centralizers are G, giving χπ(g′⁻¹)χτ(g⁻¹)/|G|.
#check doubleCharacterEntry_comm

/-! ## 3.3. Quantum groups at roots of unity -/

-- Theorem 3.3.1 · p. 62. Statement only. For κ∈ℤ₊ set q=exp(πi/(mκ)).
-- Finite-dimensional, weight-decomposed modules over the divided-power specialization
-- form a ribbon category. The grading requires eᵢ⁽ⁿ⁾ and fᵢ⁽ⁿ⁾ to shift weights by ±nαᵢ.

-- Definition 3.3.2 · pp. 62–63. Specialize the integral submodule generated by
-- the highest weight line in the generic Vλ. Its weight multiplicities are classical.
-- For sl₂ use vᵢ=f⁽ⁱ⁾v₀: K acts by q^(n−2i), evᵢ=[n−i+1]vᵢ₋₁ and fvᵢ=[i+1]vᵢ₊₁.
-- At κ=3, n=3, span(v₁,v₂) is a nonsplit submodule even for the divided-power algebra.
#check quantumInteger

-- Theorem 3.3.4 · p. 63. For q=exp(πi/κ) ≠ ±1, Vₙ is irreducible if n<κ;
-- dim_q(Vₙ)=[n+1] vanishes iff κ∣n+1. The divisibility step below holds for arbitrary
-- q≠q⁻¹ using the order of q². Statement only for irreducibility and the trace computation.
#check quantumInteger_eq_zero_iff

-- Theorem 3.3.5 · pp. 63–64. Statement only. For κ≥h∨ (in particular the interior
-- levels considered in the text), the Weyl quantum dimension is zero exactly when
-- (λ+ρ,α)=ℓκ for some root α and integer ℓ. It is χλ(q^{2ρ}); the Weyl denominator
-- formula makes this a product of quantum-integer ratios.
-- The form ( , ) gives squared length 2 to long roots, whereas (( , )) uses short roots.

-- Theorem 3.3.6 · p. 64. Statement only for the affine claims. Wᵃ is the Coxeter
-- group generated by finite simple reflections and the reflection in (x,θ)=κ,
-- isomorphic to W⋉κQ∨. The closed shifted fundamental alcove has λ+ρ dominant
-- with (λ+ρ,θ∨)≤κ. For sl₂ it is [−1,κ−1]. The unshifted finite Weyl subgroup is:
#check RootPairing.weylGroup

-- Lemma 3.3.7 · pp. 64–65. Statement only. For f in ℂ[P] invariant or anti-invariant
-- under W, f(q^{2μ}) transforms under the affine action by the same sign. Equality of
-- evaluations on all invariant f characterizes membership in the same affine Weyl orbit.

-- Corollary 3.3.8 · p. 65. Statement only. The extension δ(q^{2(λ+ρ)})/δ(q^{2ρ})
-- of quantum dimension to all weights is anti-invariant for the shifted affine action.

-- Theorem 3.3.9 · pp. 65–66. Statement only. For dominant λ with (λ+ρ,θ∨)<κ,
-- Vλ is irreducible and its quantum dimension is positive. Linkage restricts any
-- highest weight of a subquotient to the shifted affine Weyl orbit of λ.

-- Proposition 3.3.10 · p. 66. Statement only. If λ,μ are in this open alcove, Vλ⊗Vμ
-- splits as a sum of open-alcove Vν with fusion multiplicities, plus Z of quantum
-- dimension zero. Objects of zero quantum dimension in the whole category do not form
-- the ideal used below.

-- Definition 3.3.11 · p. 66. A tilting module T and its dual both have finite filtrations
-- by Weyl modules (the book calls these composition series; Weyl factors can be reducible).

-- Examples 3.3.12 · p. 66. For λ in the alcove, Vλ*≅V_{−w₀λ}, hence Vλ is tilting.
-- At sl₂, κ=3 there is a self-dual six-dimensional tilting module extending V₁ by V₃;
-- the short exact sequence does not split.

-- Theorem 3.3.13 (Andersen–Paradowski) · p. 67. Statement only. Tiltings are closed
-- under duals, sums, tensors and summands. Each dominant λ labels a unique indecomposable
-- Tλ with highest weight λ of multiplicity one and other weights lower. In the alcove Tλ=Vλ,
-- outside it dim_q Tλ=0; every tilting module has nonnegative quantum dimension.

-- Corollary 3.3.14 · p. 67. Statement only. The full category of tilting modules inherits
-- the ribbon structure; quotients of its objects in the ambient category may fail to be tilting.

-- Definition 3.3.15 · p. 67. T is negligible when every endomorphism has zero ribbon trace.
#check NegligibleObject

-- Lemma 3.3.16 · p. 67. Statement only. The negligible tiltings are precisely finite
-- sums of Tλ with λ outside the alcove, allowing multiplicities and the empty sum.

-- Definition 3.3.17 · p. 67. An arrow f is negligible when tr(fg)=0 for every return
-- map g. This includes every arrow to or from a negligible object.
#check NegligibleMorphism
#check negligibleObject_iff_id

-- Lemma 3.3.18 · p. 67. Negligible morphisms form an ideal under composition on
-- either side. Statement only for duals and tensor products of negligible morphisms
-- and for closure of negligible objects under duals, tensoring and direct summands.
#check NegligibleMorphism.comp
#check NegligibleMorphism.precomp

-- Definition 3.3.19 · p. 67. Cⁱⁿᵗ has the same objects as the tilting category, with
-- arrows modulo negligible morphisms. The congruence below constructs this quotient on
-- any linear ribbon category. Statement only for the tilting specialization: negligible
-- objects become zero, and the quotient is a split semisimple abelian ribbon category
-- with positive dimensions on nonzero objects.
#check quotient_eq_iff_negligible

-- Theorem 3.3.20 · pp. 67–68. Statement only. The quotient is modular, with simples
-- indexed by the open alcove. The normalized s is the alternating sum
-- ∑_w det(w) q^{2((w(λ+ρ),μ+ρ))} times a common phase divided by √|P/κQ∨|.
-- With the positive exponent printed in (3.3.7), the phase giving the positive
-- sl₂ vacuum entry of Example 3.3.22 is (−i)^|Δ₊|, correcting i^|Δ₊| there.
-- tλλ=q^{((λ,λ+2ρ))}; D=√|P/κQ∨| / ∏_{α>0}2sin(π(α,ρ)/κ);
-- ζ=exp(2πic/24) with c=(κ−h∨)dim(g)/κ.

-- Lemma 3.3.21 · p. 68. The character sum on P/κQ∨ equals its cardinality if
-- α∈κQ∨ and zero otherwise. Mathlib proves the general finite-character sum;
-- identifying the annihilator of this lattice pairing is statement only.
#check AddChar.sum_eq_ite

-- Example 3.3.22 · pp. 68–69. For sl₂, sₐᵦ=√(2/κ)sin(π(a+1)(b+1)/κ),
-- 0≤a,b≤κ−2. Symmetry is immediate from the product in the argument. At rational
-- nonintegral κ the analogous matrix may be singular. For integral κ the Kac–Peterson
-- character matrices agree after dividing the diagonal twist by ζ.
#check slTwoS
#check slTwoS_symm
-- At level 2 (κ=4), reordering the Ising labels and dividing the EGNO matrix by 2
-- gives exactly the three-by-three sine table. This identifies the S entries.
#check slTwoS_level_two_eq_ising
#check Ising.sMatrix_eq

-- Proposition 3.3.23 · p. 69. Statement only. At level k=κ−h∨ the complexified
-- Verlinde algebra is the classical complexified representation ring modulo the
-- linear span of [Vλ]−det(w)[V_{w·λ}] for w∈Wᵃ with both weights dominant.

end Chapter03
end books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors
