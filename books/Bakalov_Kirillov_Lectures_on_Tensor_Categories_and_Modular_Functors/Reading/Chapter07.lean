/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 22:52:02 +08:00
-/
module

public import CatLib.LieTheory.AffineCurrents
public import CatLib.ConformalBlocks.Coinvariants
public import CatLib.LinearAlgebra.TateLattices
public import CatLib.LinearAlgebra.CliffordPairing
public import CatLib.CommutativeAlgebra.DivisorReduction
public import CatLib.Models.SlTwo.LevelTwo
public import CatLib.ModularFunctor.HandleBlocks
public import CatLib.TensorCategory.Ribbon.Basic
public import Mathlib.Algebra.LieRinehartAlgebra.Defs
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.RingTheory.LaurentSeries
import CatLib.CommutativeAlgebra.FreeThickenings
import CatLib.ConformalBlocks.CoinvariantBaseChange
import CatLib.ConformalBlocks.ColatticeDeterminant
import CatLib.ConformalBlocks.FormalCoordinateFlow
import CatLib.ConformalBlocks.LaurentPolarization
import CatLib.ConformalBlocks.NormalCrossingMonodromy
import CatLib.ConformalBlocks.PrincipalParts
import CatLib.ConformalBlocks.SewingTensor
import CatLib.ConformalBlocks.LogarithmicResidues
import CatLib.ConformalBlocks.Thickening
import CatLib.LieTheory.CharacterSplitting
import CatLib.LieTheory.HighestWeight.Casimir
import CatLib.LieTheory.LocallyNilpotentGenerators
import CatLib.Models.VerlindeTwo.QuantumQuotient
import CatLib.Models.SlTwo.QuantumRibbon
import CatLib.Models.VerlindeTwo.ThreePoint
import CatLib.Models.SlTwo.SU2
import CatLib.Models.WZW.AllTypes
import CatLib.Modular.WZW.Gaussian
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.PowerSeries.Substitution

/-! # Chapter 7. Wess–Zumino–Witten Model

Fix a finite-dimensional simple complex Lie algebra 𝔤. The level k of a representation
is the scalar by which the affine central element acts. The chapter constructs conformal
blocks by dualizing coinvariants with **dual insertions**, and sews them at the nodes.
-/

namespace books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors

open CatLib.ConformalBlocks CatLib.LieTheory

open CatLib

section Chapter07

-- Theorem 7.0.1 · p. 173. Statement only. For positive integral level k the integrable
-- affine category Oₖⁱⁿᵗ admits a modular tensor structure. Its fusion product is
-- characterized by sphere conformal blocks in Corollary 7.9.3.
-- The recoupling model at each sl₂ level has a modular structure and
-- the expected simples. Identifying the model with the affine category
-- by means of conformal blocks is a separate assertion.
#check SlTwo.SU2.modular
#check SlTwo.SU2.labels
-- Moving the outgoing line to infinity recovers the three-point block.
-- Its rank determines the truncated tensor product at every level.
#check SlTwo.SU2.threePoint
#check SlTwo.SU2.threePoint_rank
#check SlTwo.SU2.tensorLines
-- The quantum group construction now works for every simple type and
-- every natural level. Its three-point ranks use the outgoing dual line.
-- An affine realization of these spaces is still required.
#check WZW.DynkinType.modular
#check WZW.quantumModel
#check WZW.quantumModel_verlinde_finrank

open CategoryTheory MonoidalCategory in
theorem wzw_threePoint_rank (t : WZW.DynkinType) (k : ℕ) (a b c : WZW.Weight t k) :
    let m := WZW.quantumModel t k
    t.verlinde k a b c =
      (Module.finrank ℂ (𝟙_ m.C ⟶ (m.line a ⊗ m.line b) ⊗ (m.line c)ᘁ) : ℂ) := by
  let m := WZW.quantumModel t k
  have e : (m.line c ⟶ m.line a ⊗ m.line b) ≃ₗ[ℂ]
      (𝟙_ m.C ⟶ (m.line a ⊗ m.line b) ⊗ (m.line c)ᘁ) :=
    (Linear.homCongr ℂ (λ_ _).symm (Iso.refl _)).trans
      (tensorRightHomLinearEquiv ℂ _ (m.line c) ((m.line c)ᘁ) _)
  exact (WZW.quantumModel_verlinde_finrank t k a b c).trans (congrArg Nat.cast e.finrank_eq)

-- Theorem 7.0.2 (Finkelberg, as stated in this edition) · pp. 173–174. Statement only.
-- At κ=k+h∨ this is equivalent as a modular tensor category to the root-of-unity
-- quantum-group subquotient Cⁱⁿᵗ(𝔤,κ) from §3.3.
-- Correction to the attribution: Finkelberg's 2013 erratum excludes E₆ and E₇
-- at level 1 and E₈ at levels 1 and 2 from his proof (doi:10.1007/s00039-013-0230-y).
-- At positive sl₂ levels the principal comparison is tensor and its
-- ribbon structure is transported. The R-matrix and affine comparisons remain.
#check QuantumSL2.Weyl.principal_tensor_equivalent
#check QuantumSL2.Weyl.Principal.ribbon_equivalent
-- The level-two calculation identifies the individual channels.
#check VerlindeTwo.Summand.rank
#check VerlindeTwo.Summand.tensorPair
#check VerlindeTwo.Summand.lineDecomposition
#check VerlindeTwo.channel_rank
#check VerlindeTwo.channelEquiv
-- In arbitrary type the trace quotient closes on the surviving alcove
-- and has the predicted character, S and dimension formulas. The affine
-- comparison functor of the theorem remains to be constructed.
#check WZW.DynkinType.survivingClosed
#check WZW.DynkinType.characters
#check WZW.quantumModel_normalizedS
#check WZW.quantumModel_qdim

/-! ### 7.1. Preliminaries on affine Lie algebras -/

-- (7.1.1) · p. 174. The completed affine algebra is 𝔤((t)) ⊕ ℂK; [a[m],b[n]] has
-- current part [a,b][m+n] and central part m δ_{m,−n}(a,b)K, with long roots of
-- square length 2. The polynomial current algebra and its signed cocycle are checked.
#check LieAlgebra.loopAlgebraEquivLaurent
#check affinePolynomialCocycle
#check AffinePolynomialAlgebra
#check affineMode_residue
-- (7.1.2)–(7.1.4) · p. 175. A level-k Weyl module is induced from its finite-dimensional
-- top, killed by positive modes. At k∉ℚ Weyl modules are irreducible and Oₖ semisimple.
-- At positive integral k the integrable category is semisimple with simples L^k_λ for
-- dominant λ satisfying ⟨λ,θ∨⟩≤k. Quotient the Weyl module by the singular vector
-- eθ[−1]^(k−⟨λ,θ∨⟩+1)vλ. Modes shift homogeneous degree by their index. D is the
-- graded restricted dual twisted by a[n]↦(−1)^n a[−n], K↦−K, and sends λ to −w₀λ.
-- These affine representation and classification results are Statement only.
-- The bound cuts out the shifted alcove, with the stated involution
-- on labels. This involution gives duality in the quantum model.
#check WZW.DynkinType.highestRoot_apply
#check WZW.DynkinType.shiftedEquiv
#check WZW.DynkinType.charge_shifted
#check WZW.DynkinType.charge_charge
#check WZW.quantumModel_labels_charge

/-! ### 7.2. Reminders from algebraic geometry -/

-- p. 176. At a regular point with local coordinate t the completed local ring is ℂ[[t]].
-- A sheaf fiber is the stalk modulo its maximal ideal. “Lisse” means locally free of
-- finite rank. O(C−p) here consists of global meromorphic functions with poles only at p.
-- Theorem 7.2.1 (Riemann–Roch consequence) · p. 176. Statement only. Prescribed
-- principal parts at distinct pᵢ are realized by a meromorphic function allowing one
-- further pole at q. Its order is bounded using the prescribed orders and the genus.
-- For disconnected nodal curves allow an auxiliary point on every component.
-- Theorem 7.2.2 · p. 176. Statement only. At a smooth q, the quotient
-- ℂ((t))/(ℂ[[t]]+O(C−q)) is finite-dimensional, including the nodal case.
-- The printed stronger pure-monomial containment fails for general parameters.
-- For the local series ingredient, Mathlib writes each nonzero Laurent series as an
-- integral power of the parameter times a power series with nonzero constant term.
#check LaurentSeries.single_order_mul_powerSeriesPart
-- If every order n>N occurs, cancel the leading coefficient at one order
-- at a time. The first N polar monomials then span the quotient regardless
-- of the lower terms in those expansions. It remains to realize the pole
-- orders by global meromorphic functions using Riemann–Roch.
#check hasEventualPoleOrders_of_order
#check principalParts_span_of_eventualPoleOrders
#check finiteDimensional_principalParts_of_eventualPoleOrders
#check finrank_principalParts_le_of_eventualPoleOrders
-- On an elliptic curve ℂ/Λ at q=0 take the local parameter t=exp(w)−1.
-- The invariant holomorphic differential dw becomes dt/(1+t). For n≥0,
-- a global function with principal part t^(−n−1) would give a differential
-- with unique residue (−1)^n, contradicting the global residue theorem.
-- This disproves the second assertion for every N in this coordinate.
-- Finite codimension only requires spanning modulo finitely many lower
-- polar terms, and is unaffected by the counterexample.
#check ellipticCoordinate_pole_residue
#check ellipticCoordinate_pole_not_mem

/-! ### 7.3. Conformal blocks: definition -/

-- Definition 7.3.1 and (7.3.1) · p. 177. Current algebra 𝔤⊗O(C−p) acts on the tensor
-- of the insertions via local expansions; the sum of residues kills the central defect.
-- The quotient is τ(C,p;V). For τ*, take the dual of this quotient for ⊗ᵢ DVᵢ.
#check CurrentCoinvariants
#check currentAction_class_zero
#check conformalBlockEquivAnnihilator
-- Lemma 7.3.2 (Beauville) · p. 178. Statement only. Insertion of a level-k Weyl module
-- at a new q gives the same coinvariants as inserting its finite-dimensional top with
-- the old currents acting there by evaluation at q.
-- Lemma 7.3.3 · p. 178. Statement only. On a connected curve, if each insertion is a
-- quotient of a Weyl module and one is integrable, passing all insertions to their
-- simple integrable quotients induces an isomorphism of coinvariants.
-- For a quotient of the tensor of insertions, the comparison is canonical
-- once the kernel lies in the span of current actions. Establishing that
-- inclusion for the affine singular vectors is still required.
#check coinvariants_quotient
#check coinvariants_quotient_mk
-- Only the defining singular generators need to vanish in coinvariants.
#check coinvariants_quotient_lieSpan
-- Corollary 7.3.4 · p. 179. Statement only. For Oₖ-insertions on a connected curve
-- with one integrable insertion, all can be replaced by their maximal integrable quotients.
-- The same generator criterion applies to an arbitrary quotient insertion;
-- identifying the maximal integrable kernel and proving vanishing remain.
#check coinvariants_quotient_lieSpan
-- Corollary 7.3.5 · p. 179. Statement only. For integrable insertions, inserting the
-- vacuum L₀ at a new marked point via its highest-weight vector preserves coinvariants.
-- The corresponding three-point rule in the quantum model is the
-- Kronecker delta. Propagation on a general curve remains open.
#check WZW.quantumModel_labels_vacuum
#check WZW.DynkinType.verlinde_vacuum
#check wzw_threePoint_rank

open CategoryTheory MonoidalCategory in
noncomputable def wzw_vacuum_insertion (t : WZW.DynkinType) (k : ℕ) (X : WZW.W t k) :
    let m := WZW.quantumModel t k
    (𝟙_ m.C ⟶ X) ≃ₗ[ℂ] (𝟙_ m.C ⟶ X ⊗ m.line (WZW.Weight.vacuum t k)) := by
  let m := WZW.quantumModel t k
  have h : m.labels (WZW.Weight.vacuum t k) = fusionUnitClass ℂ :=
    WZW.quantumModel_labels_vacuum t k
  let e : m.line (WZW.Weight.vacuum t k) ≅ 𝟙_ m.C :=
    (m.repIso _).symm ≪≫ eqToIso (congrArg SimpleClass.rep h) ≪≫ fusionUnitClassRepIso ℂ
  exact Linear.homCongr ℂ (Iso.refl _) ((ρ_ X).symm ≪≫ (Iso.refl X ⊗ᵢ e.symm))

-- Proposition 7.3.6 · p. 179. Statement only. Integral-level integrable insertions have
-- finite-dimensional coinvariants on each compact marked curve.
-- Lemma 7.3.7 · p. 179. If Lie generators of a finite-dimensional Lie
-- algebra act locally nilpotently on a finitely generated module, that module is
-- finite-dimensional.
-- In characteristic zero, the stable range of ad x acts trivially if x acts
-- locally nilpotently. Interpolate the finite exponential of ad x on y to
-- place [x,y] in the linear span of locally nilpotent elements. Extract a
-- basis from this span, then apply ordered PBW monomials to the generators.
#check LocallyNilpotentOn.ad_bound
#check LocallyNilpotentOn.lie_mem_span
#check span_locallyNilpotent_eq_top
#check finite_orderedPowers
#check finiteDimensional_of_locallyNilpotent_basis
#check finiteDimensional_of_locallyNilpotent_generators
-- Proposition 7.3.8 · pp. 179–180. Statement only. On ℙ¹ the coinvariants of Weyl
-- modules are the ordinary 𝔤-coinvariants of the tensor of their tops. For integrable
-- quotients also divide by the image of T^(k+1), where T=Σᵢ zᵢ eθ^(i) for finite zᵢ.
-- p. 180. With insertions at 0 and ∞ and Weyl modules at zᵢ, the dual coinvariants
-- are loop intertwiners from V₀⊗(⊗ᵢ Vλᵢ(zᵢ)) into the completion of D V∞.
-- The three-point sl₂ dimensions give the fusion multiplicities of (3.3.24).
-- The ranks are known in the algebraic model. The quotient by T^(k+1)
-- and its comparison with these ranks are still needed.
#check SlTwo.SU2.threePoint_rank
#check wzw_threePoint_rank
#check WZW.DynkinType.kacWalton_integral
-- Remark 7.3.9 · p. 181. For integrable insertions, higher current-algebra homology
-- factors as H₀ with those coefficients tensored with homology with trivial coefficients.

/-! ### 7.4. Flat connection in the bundle of conformal blocks -/

-- Theorem 7.4.1 · p. 181. Statement only. For smooth families with formal local
-- coordinates and integrable labels, the coinvariants form a vector bundle, with
-- projectively flat connection, functorial under base change.
-- Coinvariants commute with every coefficient-algebra extension when both
-- currents and insertions extend. This identifies classes of pure tensors.
-- Identifying geometric currents after base change and lissity remain.
#check currentRelations_baseChange
#check coinvariantsBaseChange
#check coinvariantsBaseChange_symm_mk
-- Lemma 7.4.2 · p. 182. At a stalk, quotienting coinvariants by 𝔪ₛ is canonically
-- equivalent to taking coinvariants after quotienting the representation by 𝔪ₛ.
-- The proof works over any coefficient ideal. Coherence of the sheaf and identification
-- of the geometric fiber's global currents remain open.
#check coinvariants_modIdeal
-- Lemma 7.4.3 · p. 182. Statement only. For a finite-rank bundle of Lie algebras
-- generated by sections xᵢ, a locally cyclic module with locally nilpotent xᵢ is coherent.
-- Proposition 7.4.4 (Sugawara) · p. 183. Statement only. In the noncritical completed
-- enveloping algebra there are degree-n operators Lₙ. Their brackets are
-- (m−n)Lₘ₊ₙ+δ_{m+n,0}(m³−m)c/12 and [Lₙ,a[m]]=−m a[m+n]. On degree d of the
-- Weyl module L₀ has eigenvalue Δλ−d, where Δλ=(λ,λ+2ρ)/(2(k+h∨)).
#check conformalWeight
#check sugawaraCharge
-- Polynomial vector fields satisfy the Witt commutator on all Laurent
-- polynomials, prior to the central extension and Sugawara construction.
#check wittMode_commutator
-- The rank-one input to Δ is the highest-weight Casimir eigenvalue.
#check slTwo_casimir_act_highest
-- A numerical specialization of (7.4.5), with dim sl₂=3 and h∨=2.
example (k : ℕ) : sugawaraCharge k 3 2 = (k : ℚ) * 3 / (k + 2) := rfl
-- Lemma 7.4.5 · p. 184. Statement only. For a global meromorphic vector field ξ and
-- current a⊗f, the commutator is a⊗ξ(f). The field acts on coinvariants by a scalar.
-- Locally the commutator with multiplication by any Laurent monomial has
-- precisely the derivative coefficient. Global residue cancellation remains.
#check wittMode_commutator_shift
-- Lemma 7.4.6 · pp. 184–185. Statement only. A vector field on the base lifts on the
-- total family off the marked sections, allowing poles there.
-- Lemma 7.4.7 · p. 185. Statement only. The local action of a lift obeys the Leibniz
-- rule on coefficients and has commutator a⊗ξ(f) with the global currents.
-- Proposition 7.4.8 · pp. 185–186. Statement only. The resulting projective action on
-- coinvariants is independent of the lift and compatible with the base O-module structure.
-- On a chart the commutator formula preserves the span of current actions.
-- A change of lift by a scalar modulo those relations gives the same
-- projective operator. Existence of lifts and the geometric Leibniz rule remain.
#check preserves_currentRelations
#check currentDescent
#check currentDescent_sub
-- A scalar commutator defect modulo currents gives exactly scalar
-- curvature downstairs. Computing the defect of geometric lifts remains.
#check currentDescent_curvature
-- Theorem 7.4.9 · p. 186. Statement only. The sheaf of coinvariants carries an action
-- of D_{Q^(c/2)} on the base, with Q the determinant line. See Theorem 7.10.1.
-- Example 7.4.10 · p. 186. With moving points and coordinates tᵢ=u−zᵢ on a fixed
-- curve, the actual flat connection on coinvariants is induced by d+Σᵢ L₋₁^(i) dzᵢ.
-- Theorem 7.4.11 (KZ) · p. 187. Statement only. On the standard punctured sphere
-- with Weyl labels, the dual connection on blocks is the restriction of the KZ connection
-- on the tensor of the finite-dimensional tops.
-- Example 7.4.12 · p. 187. Replacing tⱼ by tⱼ/z gives d+L₀^(j) dz/z. The positive
-- loop acts by exp(−2πiΔλ) on coinvariants and exp(2πiΔλ) on conformal blocks.
#check twist_independent_of_degree
-- Proposition 7.4.13 · pp. 187–188. Statement only. For the simple jth insertion,
-- declaring z^(deg vⱼ)⊗ᵢvᵢ equivariant descends to coinvariants; on invariant sections
-- ∇_{z∂z} acts by Δλ.
-- On the logarithmic cover the degree factor cancels the integral shift
-- in the residue. Descent of the equivariant insertion still needs proof.
#check graded_log_deriv
-- Invertible coordinate changes intertwining currents induce invertible
-- maps on the quotient. The geometric scaling intertwiner remains.
#check coinvariantsOfCoordinateChange
#check coinvariantsOfCoordinateChange_mk
-- Corollary 7.4.14 · p. 188. Statement only. The canonical extension to z=0 is
-- logarithmic; a homogeneous representative f(z)⊗ᵢvᵢ is regular when f has pole
-- order at most −deg vⱼ, and its basis representative vanishes to that order.
-- Example 7.4.15 · p. 188. The constant pointed family has connection d. Adding a
-- moving vacuum mark preserves the connection through the vacuum insertion isomorphism.

/-! ### 7.5. From local parameters to tangent vectors -/

-- Lemma 7.5.1 · p. 189. Statement only. A flat bundle on a K-torsor trivializes by
-- horizontal transport exactly when its infinitesimal horizontal action integrates to K.
-- Lemma 7.5.2 · p. 189. Statement only. For integrable labels the Sugawara action of
-- t²ℂ[[t]]∂ₜ integrates to changes of formal parameter with identity first jet.
-- The scalar substitutions with invertible linear term do have two-sided
-- compositional inverses. An action on the modules must still be integrated.
#check PowerSeries.subst_substInvOfIsUnit_left
#check PowerSeries.subst_substInvOfIsUnit_right
-- The additive subgroup t/(1−at) has infinitesimal generator t²∂ₜ.
-- Finite exponentials integrate a nilpotent operator on a truncation.
-- Integration of the full positive-mode Lie algebra on the affine
-- module, including compatibility among its different modes, remains.
#check quadraticCoordinateFlow_add
#check quadraticCoordinateFlow_generator
#check nilpotentModeFlow
-- Remark 7.5.3 · p. 189. Allowing nontrivial linear term introduces exp(2πiΔλ),
-- which can obstruct integration to the whole formal coordinate group.
-- Definition 7.5.4 · pp. 189–190. A Harish-Chandra pair (𝔤,K) has Lie K ⊆ 𝔤 and
-- an action of K on 𝔤 extending its adjoint action, differentiating to the bracket.
-- Definition 7.5.5 · p. 190. A finite-dimensional (Θ_M,K)-module is a K-equivariant
-- flat bundle on M with agreeing infinitesimal actions.
-- Lemma 7.5.6 · p. 190. Statement only. Such a bundle on the K-torsor M descends to
-- a flat bundle on M/K.
-- Theorem 7.5.7 · p. 190. Statement only. Coinvariants over a smooth family with
-- tangent-decorated marks and integrable labels carry a base-change-compatible
-- projectively flat connection, independent of all higher jets of the local coordinates.
-- Corollary 7.5.8 · p. 190. Statement only. The labeled moduli stack consequently
-- carries the projectively flat bundle of coinvariants.

/-! ### 7.6. Families of curves over a formal base -/

-- Definition 7.6.1 · p. 191. If q cuts out D, the nth thickening has functions
-- O_S/(q^(n+1)); a module F restricts to F/q^(n+1)F.
-- Lemma 7.6.2(i) · p. 191. At a point of D the stalk of a coherent sheaf
-- is a finite module over a Noetherian local ring. Freeness on every
-- thickening implies freeness of that stalk by Nakayama and Krull intersection.
-- Away from D local freeness is assumed. The check is at the stalk level.
#check free_of_free_thickenings
-- Correction to (ii). The printed
-- assertion of left exactness for a coherent cokernel is false. Take the germ ring
-- R=ℂ{q} and 0→R —q→ R → R/(q)→0. Reduction to D makes the first map zero
-- on R/(q)≠0. A flat cokernel suffices, as does vanishing of the relevant first Tor.
#check divisorReduction_loses_injectivity
-- Example 7.6.3 · p. 191. Over a one-dimensional base the truncated ring of germs is
-- ℂ[q]/(q^(n+1)). The Euler field q∂q descends, since it preserves the defining ideal.
-- Definition 7.6.4 · p. 192. A logarithmic flat connection on D⁽ⁿ⁾ is a finite-rank
-- locally free module over its functions with the action of truncated log operators.
-- Lemma 7.6.5 · p. 192. On a chart, a logarithmic field x has x(q)=a(x)q.
-- The Leibniz rule makes q^(n+1)F a Lie submodule, so the quotient inherits
-- the Lie action and its bracket identity. For a regular connection the
-- operator for a field vanishing on D is q times an operator and reduces to zero.
#check logAction_pow
#check thickeningRelations
#check regularAction_specialFiber
-- Definition 7.6.6 · p. 192. Give a stable family over D and a flat O_D⁽ⁿ⁾-algebra
-- sheaf on its total curve reducing modulo q to its functions. Marks and formal
-- coordinates lift along this thickening.
-- Lemma 7.6.7 · p. 192. Statement only. A nonsingular such family is locally the
-- restriction of an analytic family near D.
-- Example 7.6.8 · pp. 192–193. At a node xy=q the thickening imposes (xy)^(n+1)=0.
-- On the first punctured branch xᵏyˡ becomes x^(k−l)qˡ, and analogously on the second.
example (x y : ℂ) (hx : x ≠ 0) (k l : ℕ) :
    x ^ k * y ^ l = (x ^ k / x ^ l) * (x * y) ^ l := by
  rw [mul_pow]
  field_simp
-- Proposition 7.6.9 · pp. 193–194. Statement only. For a smooth special family with
-- integrable labels the thickened coinvariants are lisse projective log-D-modules;
-- base fields vanishing on D act trivially on the reduction.
-- Arbitrary algebra base change applies in particular to each truncated
-- coefficient ring. The geometric log connection and lissity remain.
#check coinvariantsBaseChange_symm_mk

/-! ### 7.7. Coinvariants for singular curves -/

-- Theorem 7.7.1 · p. 194. Statement only. For a one-node stable curve with integrable
-- labels, normalization gives τ(C) ≅ ⨁_{λ∈Pₖ} τ(Cᵛ;…,Lλ,DLλ) by inserting the
-- canonical tensor in the finite-dimensional tops at the two preimages of the node.
-- The insertion is independent of basis and killed by the diagonal Lie
-- algebra. In the fusion model the two four-point rank sums agree.
-- Descent and invertibility for the nodal curve remain open.
#check sewingTensor_eq_sum
#check sewingTensor_lie_zero
#check WZW.DynkinType.verlinde_assoc
-- Lemma 7.7.2 · p. 195. Statement only. Inserting the cyclic vector 1 of the induced
-- two-point module U on the normalization identifies its coinvariants with those on C.
-- In U this vector is killed by both positive current algebras and the diagonal 𝔤.
-- Lemma 7.7.3 · p. 195. Statement only. The maximal integrable quotient of U is
-- ⨁_{λ∈Pₖ} Lλ⊗DLλ, each dual pair occurring once.
-- The multiplicity of the vacuum is exactly one for dual pairs and
-- zero otherwise in the quantum model. Identifying U is a separate step.
#check WZW.DynkinType.verlinde_unit
#check WZW.quantumModel_labels_charge

open CategoryTheory MonoidalCategory Limits CatLib.ModularFunctor in
attribute [local instance] Abelian.hasFiniteBiproducts in
noncomputable def wzw_handle (t : WZW.DynkinType) (k : ℕ)
    [Fintype (SimpleClass (WZW.W t k))] :
    let m := WZW.quantumModel t k
    (⨁ fun a : WZW.Weight t k => m.line a ⊗ m.line (t.charge k a)) ≅
      handleObject (C := m.C) ℂ := by
  let m := WZW.quantumModel t k
  let e := Fintype.equivFin (SimpleClass m.C)
  refine biproduct.whiskerEquiv (g := handleSummand (C := m.C) ℂ)
    (m.labels.trans e) (fun a => ?_)
  simp only [handleSummand, Equiv.trans_apply, e, Equiv.symm_apply_apply]
  have h : m.labels (t.charge k a) = fusionDualClass ℂ (m.labels a) :=
    WZW.quantumModel_labels_charge t k a
  rw [← h]
  exact m.repIso a ⊗ᵢ m.repIso _

/-! ### 7.8. The gluing axiom for the bundle of coinvariants -/

-- Proposition 7.8.1 · p. 196. Statement only. Across a smooth one-node divisor, the
-- sheaf of coinvariants carries the log differential-operator action (projective before
-- fixing the central twist).
-- Lemma 7.8.2 · p. 196. Statement only. Base fields tangent to the divisor lift locally
-- to fields with poles only along the marked sections.
-- Example 7.8.3 · pp. 196–197. For uv=qw² the central fiber is two lines with
-- branch parameters t′=u/w and t″=v/w. The logarithmic field q∂q can be lifted by
-- scaling one branch. The normalized bundle descends along (v′,v″)↦v′⊗v″ because
-- dual labels have equal conformal weight.
theorem wzw_dual_weight (t : WZW.DynkinType) (k : ℕ) (a : WZW.Weight t k) :
    (t.charge k a).casimir = a.casimir := by
  have eq := t.levelForm.invariant t.longest (t.charge k a).shifted (t.charge k a).shifted
  rw [t.charge_shifted, map_neg, LinearMap.map_neg₂, neg_neg, a.shifted_norm,
    WZW.Weight.shifted_norm] at eq
  exact add_right_cancel eq.symm

-- Proposition 7.8.4 · pp. 197–198. Statement only. Restricting log tangent fields to D
-- gives the extension O_D ↪ Θ_S⁽⁰⁾ ↠ Θ_D, identified with first-order operators on
-- the conormal line. The restricted logarithmic differential-operator algebra agrees
-- with the corresponding restriction on the normal bundle.
-- Theorem 7.8.5 · p. 198. Statement only. Every τ⁽ⁿ⁾ is lisse; insertion of the
-- completed homogeneous canonical tensors identifies all graded quotients Grₙτ with
-- their normalized analogues as modules for the restricted log operators.
-- Proposition 7.8.6 · p. 199. Statement only. Inserting the sum over λ,i of
-- (−q)^(−deg eλᵢ) eλᵢ⊗eλᵢ* ⊗ q^Δλ gives an isomorphism from τ⁽ⁿ⁾ to the twisted
-- coinvariants of the auxiliary normalized family. The sum is finite modulo q^(n+1).
-- For a fixed label and coefficients grouped by degree the sum stabilizes
-- after n. Each actual homogeneous canonical tensor is basis-independent
-- and diagonal-invariant. Descent through the affine current relations and
-- invertibility of sewing on the twisted coinvariants remain open.
#check sewingTensor_eq_sum
#check sewingTensor_lie_zero
#check gradedSewingTensor_stabilizes
-- Proposition 7.8.7 · pp. 199–200. Statement only. Multiplying on the first extra
-- homogeneous factor by (−q)^(deg v′) identifies the twisted normalized graded
-- quotients with those of the monodromic normalization bundle.
-- Theorem 7.8.8 · p. 201. Statement only. The original sheaf is lisse with logarithmic
-- connection and its boundary specialization, pulled back by clutching, is canonically
-- isomorphic to the normalized sum.
-- Scalar extension commutes with the full finite sum on the normalized
-- side. Identifying the smoothed sheaf with this sum remains open.
#check normalizedBlockBaseChange
-- Corollary 7.8.9 · p. 201. Statement only. Boundary monodromy on coinvariants is
-- diagonalizable with eigenvalues exp(−2πiΔλ).
-- On a scalar summand the positive loop gives this sign. The decomposition
-- into such summands requires the normalization theorem.
#check logHorizontal_turn
-- On the normalized finite label sum these eigenspaces span, including
-- collisions between different labels' eigenvalues. The geometric
-- identification with the smoothed module requires Theorem 7.8.8.
#check boundarySummandMonodromy_eigenspaces

theorem wzw_twist (t : WZW.DynkinType) (k : ℕ) (a : WZW.Weight t k) :
    a.twist = Complex.exp (2 * Real.pi * Complex.I *
      conformalWeight (a.casimir : ℂ) ((k : ℂ) + t.dualCoxeter)) := by
  unfold WZW.Weight.twist conformalWeight
  congr 1
  rw [div_mul_eq_div_div]
  ring

theorem wzw_coinvariant_turn (t : WZW.DynkinType) (k : ℕ) (a : WZW.Weight t k) :
    Complex.exp (-conformalWeight (a.casimir : ℂ) ((k : ℂ) + t.dualCoxeter) *
      (2 * Real.pi * Complex.I)) = a.twist⁻¹ := by
  rw [wzw_twist, ← Complex.exp_neg]
  congr 1
  ring

/-! ### 7.9. WZW modular functor -/

-- Theorem 7.9.1 · p. 202. Statement only. With positive integral level and integrable
-- labels the coinvariant bundles form a modular functor of additive charge −c/2.
-- Corollary 7.9.2 · p. 202. Statement only. Dualizing coinvariants of the dual labels
-- gives the WZW modular functor on conformal blocks, of additive charge c/2.
-- On scalars duality inverts the multiplier of the coinvariants.
#check chargeMultiplier_neg
-- On the contragredient Lie module the central scalar itself changes sign.
#check dual_scalar_charge
-- Dualizing all labels preserves the fusion coefficients and twists.
#check WZW.DynkinType.verlinde_charge
#check WZW.DynkinType.twist_charge
#check wzw_dual_weight
-- Corollary 7.9.3 · p. 202. Statement only. In Oₖⁱⁿᵗ the tensor unit is L₀, the twist
-- is exp(2πiL₀), and Hom(𝟙,V₁⊠⋯⊠Vₙ) is the fiber of blocks on the standard
-- punctured sphere. The text invokes rigidity; its modular matrices also act on affine
-- characters. EGNO's checked definition of the modularity condition is
#check RibbonStructure.IsModular
-- For an already modular category, the dimension of this algebraic Hom at genus zero
-- follows from the surface-block formula. Its identification with a WZW fiber is open.
#check CatLib.ModularFunctor.surfaceBlock_verlinde
-- For sl₂ at level 2 the sine matrix of §3.3 is checked against EGNO's Ising matrix.
#check slTwoS_level_two_eq_ising
-- The algebraic model gives the normalized S-matrix and twists at every
-- sl₂ level. The comparison with affine characters is still needed.
#check SlTwo.SU2.normalizedS_eq
#check SlTwo.SU2.twist_line
-- The same checks for the quantum model in arbitrary simple type.
#check WZW.quantumModel_labels_vacuum
#check WZW.quantumModel_normalizedS
#check WZW.Model.twist
#check wzw_twist
#check wzw_threePoint_rank
-- For every rank-one label, the ribbon twist agrees with the exponential
-- of the Sugawara conformal weight of the finite-dimensional top.
example (k : ℕ) (j : SlTwo.Weight k) :
    SlTwo.twist k j = Complex.exp (2 * Real.pi * Complex.I *
      conformalWeight ((j.val : ℂ) * (j.val + 2) / 2) ((k : ℂ) + 2)) := by
  unfold SlTwo.twist conformalWeight
  congr 1
  ring
-- Theorem 7.9.4 · pp. 202–203. Statement only. For k∉ℚ the blocks define a genus-zero
-- modular functor with Drinfeld's ribbon category, using Weyl labels.
-- Remark 7.9.5 · p. 203. Finiteness and nodal factorization are the two steps requiring
-- input specific to the WZW modules; the same strategy is discussed for minimal models.

/-! ### 7.10. Calculation of the central charge -/

-- Theorem 7.10.1 · pp. 203, 211–212. Statement only. For the smooth pointed family
-- π the sheaf of coinvariants is a D_{Q^(c/2)}-module, where Q=det Rπ_*O and
-- c=k dim(𝔤)/(k+h∨). The following construction explains the factor one half.
-- pp. 204–205. Semi-infinite wedges on ℂ((t)) have increasing indices eventually
-- consecutive. Clifford multiplication is exterior insertion and signed contraction.
-- Definition 7.10.3 · p. 204. C(V) is generated by V and its continuous dual V*:
-- like generators anticommute, and vφ+φv=φ(v). For Q(v,φ)=φ(v) this is the polar
-- relation in Mathlib's Clifford algebra.
#check clifford_vector_covector
-- Remark 7.10.4 · p. 204. Continuity uses the t-adic topology on V and discrete ℂ.
-- Definition 7.10.6 · p. 205. The extension of continuous gl(V) consists of pairs
-- (D,φ) whose commutators on semi-infinite forms implement φ on vectors and −φ* on
-- covectors. Scalars form the kernel. A polarization gives the cocycle
-- tr(φ₊₋ψ₋₊ − ψ₊₋φ₋₊) in (7.10.4).
-- Definition 7.10.9 · p. 206. U≺W means U⊆W+F for a finite-dimensional F; mutual
-- almost containment is commensurability. Equivalently both quotients by U∩W are finite.
#check AlmostContained
#check commensurable_equivalence
-- Definition 7.10.10 · p. 206. A Tate space carries a separated, covering family of
-- pairwise commensurable basic lattices, directed downwards by inclusion.
#check TateLattices
-- Example 7.10.11 · p. 206. The lattices tᵏℂ[[t]] in ℂ((t)) and their finite sums
-- at distinct marked points give the local Tate spaces used here.
#check LaurentSeries
-- Lemma 7.10.13 · p. 207. Give the ground field its discrete topology. The lattice
-- family defines a linear topology; a functional is continuous iff its kernel contains
-- a basic lattice. A linear map is continuous iff each basic target lattice pulls back
-- to a subspace containing a basic source lattice. Its image of any basic source lattice
-- lies in any given target lattice up to a finite-dimensional supplement.
#check TateLattices.hasBasis_zero
#check TateLattices.continuous_functional_iff
#check TateLattices.continuous_linearMap_iff
#check TateLattices.image_almostContained
-- The book identifies the continuous bidual with V; this needs completeness
-- for the lattice topology: the polynomials with lattices tⁿℂ[t], n≥0, satisfy 7.10.10,
-- while their continuous bidual contains all formal power series. The negative-transpose
-- isomorphism of endomorphism Lie algebras under continuous duality remains open.
-- Definition 7.10.14 · p. 207. For lattice U the semi-infinite wedge module is generated
-- by a vacuum killed by all u∈U and all continuous covectors annihilating U.
-- Lemma 7.10.16 · p. 207. Statement only. Each resulting Clifford module is irreducible.
-- Lemma 7.10.17 · p. 207. Statement only. Changing the lattice gives an isomorphic
-- Clifford module, uniquely up to multiplication by a nonzero scalar.
-- Definition 7.10.18 · p. 208. For any Tate space repeat Definition 7.10.6 on this
-- semi-infinite wedge module. Projection onto gl(V) is surjective with scalar kernel.
-- Definition 7.10.19 · p. 208. A colattice X meets a lattice U in finite dimension and
-- has X+U of finite codimension.
#check IsColatticeAt
-- Lemma 7.10.20 · p. 208. Statement only. Coinvariants of the semi-infinite wedge
-- by X and its annihilator form the line det(U∩X)* ⊗ det(V/(U+X)).
-- For each finite-dimensional factor the top exterior power has rank one.
-- This leaves the identification with Clifford coinvariants to prove.
example (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    Module.finrank ℂ (⋀[ℂ]^(Module.finrank ℂ V) V) = 1 := by
  rw [exteriorPower.finrank_eq, Nat.choose_self]
-- The colattice hypotheses make the full indicated tensor product a line.
#check colatticeDeterminant_finrank
-- Proposition 7.10.21 · p. 208. Statement only. The central extension over the
-- stabilizer of X acts on this line with central weight one. Its kernel splits the extension.
-- For any character of nonzero central weight the restriction of the
-- projection to its kernel is a Lie isomorphism. This proves the splitting
-- step here and at weight −2 in 7.10.23, given the respective line actions.
#check characterKernelEquiv
-- An action on an actual line produces its character by trace; a central
-- scalar acts with that same weight in the character.
#check determinantCharacter_bracket
#check determinantCharacter_scalar
-- Lemma 7.10.22 · p. 209. Statement only. For global meromorphic functions X=O(C−p),
-- local fields F and regular local lattice F₀, H⁰(C,O)=X∩F₀ and H¹(C,O)=F/(X+F₀).
-- Proposition 7.10.23 · p. 209. Statement only. The Virasoro extension over global
-- meromorphic vector fields splits by acting on det H⁰(C,O)* ⊗ det H¹(C,O);
-- its central element acts there by −2.
-- Opposite Laurent modes cross the regular lattice on a finite interval.
-- The trace of their crossing blocks gives −2 times (m³−m)/12. Extending
-- the action to the determinant of global cohomology remains.
#check wittMode_single
#check witt_polarization_trace
-- Definition 7.10.24 · p. 210. A Lie algebroid has an O-linear anchor to vector fields,
-- preserving brackets and giving [x,fy]=f[x,y]+anchor(x)(f)y. Its action on a sheaf
-- satisfies the corresponding Leibniz rule. The sectionwise formulation in Mathlib is
#check LieRinehartAlgebra.anchor
-- Example 7.10.25 · p. 210. First-order operators in a line bundle form a Lie algebroid.
-- Giving an algebroid action on the line is equivalent to a morphism to this algebroid.
-- Proposition 7.10.26 · p. 211. Statement only. The extension of the algebroid of
-- lifted base fields acts canonically on the relative determinant line Λ=Q⁻¹ with weight one.
-- Corollary 7.10.27 · p. 211. Statement only. Modulo the canonically split vertical
-- fields, this extension is the algebroid of first-order operators on Λ.
-- Remark 7.10.28 · p. 212. The authors expect the same charge calculation for modular
-- functors from rational conformal field theory with Virasoro charge c; they do not
-- give a general definition of rational CFT in this edition.

end Chapter07

end books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors
