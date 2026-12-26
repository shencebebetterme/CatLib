/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:15:46 +08:00
-/
module

public import CatLib.HopfAlgebra.AntipodeComultiplication
public import CatLib.HopfAlgebra.FiniteDualCoalgebra
public import CatLib.HopfAlgebra.GroupAlgebraIntegral
public import CatLib.HopfAlgebra.GrouplikeLines
public import CatLib.HopfAlgebra.SubalgebraFreeness
public import CatLib.HopfAlgebra.IntegralPairingNakayama
public import CatLib.HopfAlgebra.Quantum.FiberGauge
public import CatLib.HopfAlgebra.Quantum.QuantumGroup
public import CatLib.HopfAlgebra.Quantum.TwistedDoubleR
public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix

/-! # Hopf algebras and quantum groups

The first sections concern ordinary coalgebras and Hopf algebras. The
twisted double illustrates how an associator modifies coassociativity.
-/

/-! ## Coalgebras and the finite dual -/

-- A right coaction has the form `ρ : V →ₗ[k] V ⊗[k] C`. Over a field,
-- the assignment `g ↦ k ∙ g` identifies grouplikes with one-dimensional subcoalgebras.
#check CatLib.RightCoaction
#check CatLib.groupLikeEquivSubcoalgebraLine

-- The finite dual `A°` of a k-algebra consists of linear forms vanishing on
-- some two-sided ideal of finite codimension. Its coproduct and counit satisfy
-- `Δ(f)(a,b) = f (a * b)` and `ε(f) = f 1`, even for infinite-dimensional A.
#check CatLib.finiteDual
#check CatLib.FiniteDual.comul_eval
#check CatLib.FiniteDual.counit_apply

-- If every finite-dimensional representation of A is zero, then `A° = ⊥`.
#check CatLib.FiniteDual.eq_bot_of_no_finite_dimensional_modules

/-! ## Antipodes, integrals and primitive elements -/

-- For a Hopf algebra over a commutative semiring, `Δ ∘ S = (S ⊗ S) ∘ flip ∘ Δ`.
#check CatLib.comul_antipode_reverse

-- The image of every Hopf map admits restricted structure. For an embedding
-- both actions on the ambient algebra are free with the same multiplicity.
#check CatLib.isHopfSubalgebra_range
#check CatLib.hopf_image_freeness
#check CatLib.hopf_embedding_bases
#check CatLib.hopf_embedding_finrank_dvd

-- Integral lines over any field, including the character in Radford's formula.
#check CatLib.IntegralPairing.left_line
#check CatLib.IntegralPairing.right_line
#check CatLib.IntegralPairing.exists_frobenius
#check CatLib.IntegralPairing.semisimple_iff_unique_normalized
#check CatLib.IntegralPairing.semisimple_iff_integral_sq
#check CatLib.IntegralPairing.semisimple_iff_integral_idempotent
#check CatLib.IntegralPairing.modulus_character
#check CatLib.IntegralPairing.coincident_iff_distinguishedCharacter
#check CatLib.HopfModulus.antipode_fourth
#check CatLib.finite_antipode_order_dvd

-- For finite G over any field, `∑ g : G, single g 1` is a two-sided integral in `k[G]`.
#check CatLib.groupAlgebra_sum_mem_integrals

-- A primitive element of a finite-dimensional bialgebra in characteristic zero vanishes.
#check CatLib.finiteBialgebra_primitive_eq_zero

/-! ## Quantum sl₂ and twists -/

-- The algebra presentation of `U_q(sl₂)` uses `E, F, K, Kinv`. For `q ≠ ±1`,
-- its commutator relation reads `E * F - F * E = (q - q⁻¹)⁻¹ • (K - Kinv)`.
#check CatLib.QuantumSL2Generator.Relation
#check CatLib.QuantumSL2
#check CatLib.quantumInteger

-- A bialgebra twist satisfies the cocycle equation and both counit normalizations.
-- For two quasi-fiber structures on the same functor, `J₂ ≫ J₁⁻¹` compares their tensor maps.
#check CatLib.IsBialgebraTwist
#check CatLib.QuasiFiberStructure.twist_comp

-- In a quasi-bialgebra the associator `Φ` conjugates the iterated coproducts.
-- A normalized invertible two-tensor `J` changes `Δ(x)` to `J⁻¹ * Δ(x) * J` and modifies `Φ`.
#check CatLib.QuasiBialgebra
#check CatLib.QuasiBialgebra.Twist.twistedDelta
#check CatLib.QuasiBialgebra.Twist.twistedAssociator

-- A quasi-antipode consists of `S, α, β` satisfying the contraction and triangle identities.
-- The quasi-Hopf condition requires such data with bijective S.
#check CatLib.QuasiAntipode
#check CatLib.QuasiBialgebra.IsQuasiHopf

/-! ## Universal R-matrices and ribbon elements -/

-- For an ordinary Hopf algebra the two hexagons accompany `Δᵒᵖ(x) = R * Δ(x) * R⁻¹`.
-- Cocommutativity and a bijective antipode give the triangular structure with `R = 1`.
#check CatLib.QuasitriangularStructure
#check CatLib.QuasitriangularStructure.ofCocommutative_isTriangular

-- A ribbon element has `Δ(v) = (v ⊗ v) * (R₂₁ * R)⁻¹`. If `R₂₁ = R⁻¹`, take `v = 1`.
#check CatLib.QuasitriangularStructure.RibbonElement
#check CatLib.QuasitriangularStructure.ribbonOne

/-! ## The twisted quantum double

Fix a finite group G, a field k and a normalized associator cocycle
`ω : G → G → G → kˣ`. Write `E(g,x)` for the basis element indexed by `(g,x)`.
The full quasi-Hopf theorem and the braided equivalence for its representations
are in `results.PointedAndGroupTheoretical`.
-/

-- The flux projections `p_g = E(g,1)` form a complete orthogonal family.
-- Their coproduct `Δ(p_g) = ∑ a, p_a ⊗ p_(a⁻¹*g)` has no cocycle factors.
#check CatLib.TwistedDouble.projections
#check CatLib.TwistedDouble.coproduct_projection

-- Left multiplication by Φ on the tensor of `E(a,x), E(b,x), E(c,x)` has
-- eigenvalue `(ω a b c)⁻¹`. The antipode is a bijection to the opposite algebra.
#check CatLib.TwistedDouble.associator_mul_triple
#check CatLib.TwistedDouble.antipode_bijective

-- The units `U_a = ∑ g, E(g,a)` give the invertible two-tensor `R = ∑ a, p_a ⊗ U_a`.
#check CatLib.TwistedDouble.translation
#check CatLib.TwistedDouble.rMatrix
