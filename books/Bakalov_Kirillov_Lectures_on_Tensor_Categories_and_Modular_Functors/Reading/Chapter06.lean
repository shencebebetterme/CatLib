/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 22:46:48 +08:00
-/
module

public import CatLib.ConformalBlocks.Monodromy
import CatLib.ConformalBlocks.CentralCharge
import CatLib.ConformalBlocks.TangentCoordinates
import CatLib.CategoryTheory.Monoidal.ArtinBraid
import CatLib.FusionCategory.Frobenius.FullPeriod
import CatLib.LieTheory.KZCurvature
import CatLib.Modular.OrientedHopfLink
import CatLib.ConformalBlocks.NormalCrossingMonodromy
import CatLib.ConformalBlocks.ColatticeDeterminant
import CatLib.ConformalBlocks.NodeCharts
import CatLib.ConformalBlocks.SewingTensor
import CatLib.Modular.AlgebraicGaussSums
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.LinearAlgebra.Projection
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.Topology.Covering.FundamentalGroupCircle
public import CatLib.ConformalBlocks.KnizhnikZamolodchikov
public import CatLib.LieTheory.EnvelopingAlgebra.SplitCasimir
public import CatLib.ModularFunctor.SurfaceBlocks
public import CatLib.ModularFunctor.HandleBlocks
public import CatLib.CategoryTheory.Monoidal.Duality.WeakRigidity
public import CatLib.ConformalBlocks.TangentMarkings
public import CatLib.TensorCategory.Ribbon.Basic
public import Mathlib.Algebra.Lie.Extension
public import Mathlib.Algebra.LieRinehartAlgebra.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # Chapter 6. Moduli Spaces and Complex Modular Functors

The curves in this chapter are complex projective curves with the analytic topology.
A mark includes a nonzero tangent vector. A bar on the moduli stack permits nodal curves.
A local system on a space `M` assigns vector spaces and parallel transport to its
fundamental groupoid. The corresponding stack constructions are stated in the text below.
-/

namespace books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors

open CatLib.ConformalBlocks CatLib.ModularFunctor

open CategoryTheory
open CatLib

section Chapter06

/-! ### 6.1. Moduli spaces and complex Teichmüller tower -/

-- Proposition 6.1.1 · p. 142. Statement only. Forgetting the marking identifies the coarse
-- genus-g moduli space with the orbit space of Teichmüller space by the mapping class group.
-- Theorem 6.1.2 (Bers) · p. 142. Statement only. Teichmüller space is complex analytic,
-- with holomorphic mapping-class action. For g > 1 it is real analytically ℝ^(6g−6).
-- The genus-one uniformizing model carries the holomorphic action.
#check UpperHalfPlane.mdifferentiable_smul
-- Example 6.1.3 · p. 142. For the torus T₁ = ℍ, Γ₁ = SL₂(ℤ), and ℍ/Γ₁ ≅ ℂ.
-- The fractional-linear action in the quotient is implemented.
#check UpperHalfPlane.coe_specialLinearGroup_apply
example : ContractibleSpace UpperHalfPlane := inferInstance

-- Definition 6.1.4 · p. 142. Type (g,n) specifies genus and n ordered distinct smooth
-- marked points, with a nonzero tangent at each. The cotangent normalized on that vector
-- determines it in turn.
#check TangentMarking
#check existsUnique_normalizedCotangent
-- Remark 6.1.5 · pp. 142–143. Forgetting tangents gives a (ℂˣ)^n-bundle over the
-- undecorated moduli space on the locus without automorphisms.
-- Theorem 6.1.6 · p. 143. Statement only. T_{g,n} is contractible, the pure mapping class
-- action is holomorphic with finite stabilizers, and its orbit space is connected M_{g,n}.
-- In the unpointed torus model of 6.1.3, positive determinant gives
-- holomorphy. Proper discontinuity gives finite stabilizers and the orbit
-- space is connected. The analytic moduli interpretation remains separate.
#check UpperHalfPlane.mdifferentiable_smul
open scoped UpperHalfPlane MatrixGroups in
example (z : ℍ) : (MulAction.stabilizer 𝒮ℒ z : Set 𝒮ℒ).Finite :=
  ProperlyDiscontinuousSMul.finite_stabilizer z
open scoped UpperHalfPlane MatrixGroups in
example : ConnectedSpace (Quotient (MulAction.orbitRel 𝒮ℒ ℍ)) := inferInstance
-- For the sphere with three ordered points normalized to 0, 1 and ∞,
-- the logarithms of the three tangent decorations give a contractible
-- chart. The integer translations are free and holomorphic. The fibers
-- of the quotient map are exactly their orbits. Identifying the deck
-- group with geometric mapping classes is an additional step.
#check decoratedTriple
#check tangentShift_add
#check tangentShift_free
#check tangentShift_holomorphic
#check tangentCoordinates_fiber
#check tangentCoordinates_quotient
-- Remark 6.1.7 · p. 143. The coarse space is irreducible and quasiprojective over ℂ.
-- The stabilizer is the pointed curve's automorphism group.
-- Theorem 6.1.8 · p. 143. Statement only. M_{g,n} is a coarse moduli space. A proper
-- flat pointed family maps analytically to it by sending s to its fiber's isomorphism class.
-- Theorem 6.1.10 · pp. 143–144. Statement only. If g>0 and n>0, or g=0 and n>1,
-- automorphisms are trivial, the action is free, the quotient is smooth, and every
-- family arises by unique base change from the universal family.
-- (6.1.2)–(6.1.3) · pp. 144–145. With tangent-decorated marks the excluded smooth types
-- are (0,0), (0,1), (1,0). The stack keeps automorphisms. A finite set A labels the marks
-- of possibly disconnected curves whose components are stable.

-- Definition 6.1.11 · p. 146. The complex Teichmüller tower takes the fundamental
-- groupoid of the stack of stable pointed curves. Its arrows are interval families with
-- endpoint identifications modulo homotopy. Mathlib's construction for spaces is
#check FundamentalGroupoid
-- Remark 6.1.12 · p. 146. A curve automorphism gives a loop via the constant family and
-- the two endpoint identifications id and the automorphism.
-- Theorem 6.1.13 · pp. 146–147. Statement only. Forgetting complex structure gives an
-- equivalence with the stable topological tower, compatible with union and gluing.
-- The fundamental group of the labeled moduli stack is the pure mapping class group.
-- Remark 6.1.14 · p. 147. Replacing a tangent by a local parameter or by an analytic
-- boundary parametrization gives equivalent groupoids. Parameters with fixed first jet
-- form a contractible space.

/-! ### 6.2. Compactification of the moduli space and gluing -/

-- pp. 147–148. A stable nodal curve has ordinary double points, finite automorphism group
-- and smooth marks. Its genus is the arithmetic genus, also the genus of a smoothing.
-- Theorem 6.2.1 (Deligne–Mumford, Knudsen) · p. 148. Statement only. The stable
-- compactification is a connected Deligne–Mumford stack with normal crossings boundary.
-- Remark 6.2.2 · p. 148. Tangent-decorated moduli remain noncompact for n>0, even over
-- the compactification of curves with marks alone.
-- Example 6.2.3 · p. 148. For (g,n)=(0,2), ℂˣ extends to ℂ by adjoining the two
-- rational components of Figure 6.1 meeting in a node.
-- (6.2.1)–(6.2.3) · pp. 148–149. The codimension-k stratum inside the boundary has
-- k+1 nodes. Its smooth part parametrizes normalizations with an unordered pair of
-- extra undecorated points. For genus zero a boundary component is an unordered
-- bipartition into two nonempty sets of marks.
-- Example 6.2.4 · pp. 149–150. Marks a+qzʺ with tangents qvʺ bubble off at q=0.
-- In homogeneous coordinates the parametrized smooth conic satisfies uv = q w².
example (q z s : ℂ) : z ^ 2 * (q * s ^ 2) = q * (z * s) ^ 2 := by ring

-- Lemma 6.2.5 · p. 150. Statement only. At a one-node curve the normal line to the
-- boundary is canonically the tensor product of the two branch tangent lines, by x y = q.
-- The clutching tensor never vanishes. This checks the linear algebra
-- independently of the construction of the normal bundle on the stack.
open scoped TensorProduct in
example {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (v : V) (w : W) (hv : v ≠ 0) (hw : w ≠ 0) : v ⊗ₜ[ℂ] w ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  intro h
  have e := congrArg (TensorProduct.lid ℂ W) (congrArg (φ.rTensor W) h)
  exact hw (by simpa [hφ] using e)
-- In nonlinear formal coordinates the mixed first jet transforms by the
-- product of both branch derivatives. Identifying these charts with the
-- stack's normal bundle still requires the nodal deformation theorem.
#check plumbing_mixed_first_jet
-- Remark 6.2.6 · p. 150. With k nodes, their k smoothing lines sum to the normal space
-- of the intersection stratum.
-- (6.2.7)–(6.2.11) · p. 151. Clutching identifies the two marks and tensors their tangent
-- vectors into a nonzero normal vector. A tubular neighborhood carries the punctured
-- normal bundle back into the smooth moduli stack. Compose the two groupoid functors.
#check FundamentalGroupoid.map_comp
-- Example 6.2.7 · pp. 151–152. At a and ∞ glue by sending zʺ to a+t zʺ, vʺ to t vʺ.
-- Nested insertions obey the following chart identity. For disjoint pairs the geometric
-- gluings commute up to canonical isomorphism, via the two-node stratum (Statement only).
#check sewingChart_assoc
-- In a common affine chart the two local node equations commute as algebra
-- quotients, fixing the classes of all functions from the original chart.
#check swapPlumbingEquations_mk

/-! ### 6.3. Connections with regular singularities -/

-- p. 153. A connection differentiates sections by the Leibniz rule. Flatness says
-- ∇²=0, or [∇_X,∇_Y]=∇_[X,Y]. Horizontal sections give its local system.
-- Definition 6.3.1 · pp. 153–154. Along a normal crossings divisor z₁⋯zₖ=0, the
-- connection matrix is a holomorphic combination of dzᵢ/zᵢ (i≤k) and dzᵢ (i>k).
-- Lemma 6.3.2 · p. 154. Statement only. A punctured coordinate ball has π₁=ℤᵏ.
-- Residues on each smooth branch have locally constant conjugacy class. Under (6.3.4),
-- all residue eigenvalue differences avoid nonzero integers and a positive circuit
-- acts by exp(−2πi Resᵢ ∇), in a suitable common identification.
-- The winding number handles a single circle. The derivative and turn
-- formulas give the scalar logarithmic system on the covering coordinate.
#check AddCircle.windingNumberIso
#check logHorizontal_deriv
#check logHorizontal_turn
-- The real torus of the punctured chart has k independent winding numbers.
-- In a simultaneous constant-residue model every deck factor is computed
-- on a common fiber; reduction of a varying flat system remains.
#check torusWinding
#check commutingResidues_turn
-- Example 6.3.3 · p. 154. For ∇=d−[[0,0],[z,1]] dz/z, one solution is (1,z log z).
-- In w=log z its derivative and continuation show precisely where the logarithm survives
-- despite exp(2πi A(0))=1.
#check resonantLogSolution_deriv
#check resonantLogSolution_turn
#check resonantLogSolution_changes

-- Definition 6.3.5 · p. 155. Regular singularity means meromorphic equivalence to
-- a logarithmic connection. Meromorphic morphisms commute with ∇ after allowing poles.
-- Remark 6.3.7 · p. 155. In the algebraic setting regularity is intrinsic to the open
-- variety. In the analytic setting the chosen extension at the boundary matters.
-- Theorem 6.3.8 · p. 155. Statement only. For each section ℂ/ℤ → ℂ there is a unique
-- logarithmic extension in a regular-singular meromorphic class whose residue eigenvalues
-- belong to that section.
-- For a scalar logarithmic system each permitted monodromy determines
-- exactly one residue in the chosen section. First determine the ambiguity.
theorem same_scalar_turn (a b : ℂ) :
    Complex.exp (-a * (2 * Real.pi * Complex.I)) =
      Complex.exp (-b * (2 * Real.pi * Complex.I)) ↔ ∃ n : ℤ, a = b + n := by
  have h : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n,hn⟩
    rw [← add_mul] at hn
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg]
    linear_combination -(mul_right_cancel₀ h hn)
  · rintro ⟨n,rfl⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg]
    ring

theorem scalar_residue_in_section (rep : ℂ → ℂ)
    (period : ∀ x (n : ℤ), rep (x + n) = rep x)
    (lift : ∀ x, ∃ n : ℤ, rep x = x + n) (m : ℂ) (hm : m ≠ 0) :
    ∃! r : ℂ, rep r = r ∧ Complex.exp (-r * (2 * Real.pi * Complex.I)) = m := by
  let b := -(Complex.log m / (2 * Real.pi * Complex.I))
  have h : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hb : Complex.exp (-b * (2 * Real.pi * Complex.I)) = m := by
    unfold b
    rw [neg_neg, div_mul_cancel₀ _ h, Complex.exp_log hm]
  refine ⟨rep b, ⟨?_, ((same_scalar_turn _ _).mpr (lift b)).trans hb⟩, ?_⟩
  · obtain ⟨n, e⟩ := lift b
    exact (congrArg rep e).trans (period b n)
  · rintro r ⟨hr, hturn⟩
    obtain ⟨n, e⟩ := (same_scalar_turn r b).mp (hturn.trans hb.symm)
    exact hr.symm.trans ((congrArg rep e).trans (period b n))
#check scalar_residue_in_section
-- Corollary 6.3.9 · p. 155. Statement only. Every such class has a nonresonant log representative.
-- Once a logarithmic extension with the chosen representatives exists,
-- the nonresonance condition follows from the section property.
#check residueSection_nonresonant
-- For diagonal systems integral monomial gauges explicitly put all residues
-- in the half-open strip, where no two differ by a nonzero integer.
#check stripResidue_gauge
#check stripResidue_re
#check stripResidue_nonresonant
-- Theorem 6.3.10 · p. 155. Statement only. Regularity along the smooth part of a normal
-- crossings divisor implies regularity along the whole divisor.
-- Theorem 6.3.11 · p. 155. Statement only. A holomorphic flat bundle on the complement
-- extends with regular singularities, uniquely up to meromorphic isomorphism.
-- For a rank-one local system on the punctured disk take the constant
-- logarithmic residue in the fundamental strip.
theorem scalar_log_extension (m : ℂ) (hm : m ≠ 0) :
    ∃! r : ℂ, stripResidue r = r ∧ Complex.exp (-r * (2 * Real.pi * Complex.I)) = m :=
  scalar_residue_in_section stripResidue stripResidue_add_int
    (fun x => ⟨-⌊x.re⌋, by simp [stripResidue, sub_eq_add_neg]⟩) m hm
#check scalar_log_extension
-- Corollary 6.3.12 (Riemann–Hilbert) · p. 155. Statement only. Horizontal sections
-- give an equivalence of regular-singular flat bundles with meromorphic arrows and
-- local systems on the complement.
-- On logarithmic lines equal monodromies give precisely the integral
-- residue shifts. The horizontal solutions then differ by the corresponding
-- Laurent monomial, which is an invertible meromorphic gauge.
theorem scalar_monomial_gauge (a b : ℂ) :
    Complex.exp (-a * (2 * Real.pi * Complex.I)) =
      Complex.exp (-b * (2 * Real.pi * Complex.I)) ↔
    ∃ n : ℤ, a = b + n ∧ ∀ w : ℂ,
      Complex.exp (-a * w) * Complex.exp w ^ n = Complex.exp (-b * w) := by
  rw [same_scalar_turn]
  constructor
  · rintro ⟨n,rfl⟩
    refine ⟨n,rfl,fun w => ?_⟩
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    ring
  · exact fun ⟨n,e,_⟩ => ⟨n,e⟩
#check scalar_monomial_gauge
-- Lemma 6.3.13 · pp. 155–156. Statement only. Regularity is equivalent to regularity
-- of every holomorphic disk pullback meeting the divisor precisely at the origin.
-- For a ramified disk map z ↦ z^(n+1), the pullback of r dz/z has
-- residue (n+1)r. This is the logarithmic monomial case of the forward direction.
theorem scalar_disk_pullback (n : ℕ) (r z : ℂ) (hz : z ≠ 0) :
    (r / z^(n+1)) * deriv (fun w : ℂ => w^(n+1)) z = ((n+1 : ℂ) * r) / z := by
  rw [deriv_pow_field]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
#check scalar_disk_pullback
-- p. 156. Flat bundles correspond to O-coherent D-modules. In a logarithmic chart
-- the tangent differential operators are generated by functions and tangent vector fields.
-- Definition 6.3.14 · p. 156. A monodromic connection on a line bundle's punctured total
-- space commutes with dilations on an equivariant vector bundle.
-- Lemma 6.3.15 · pp. 156–157. Statement only. Specialization to the normal bundle of a
-- smooth divisor, or to one component over its smooth stratum, gives a monodromic
-- regular-singular connection with the same normal monodromy.
-- Remarks 6.3.16 · p. 158. Nearby cycles describe specialization. Resonant logarithmic
-- presentations can first be replaced by the extension of Theorem 6.3.8.
-- Lemma 6.3.17 · p. 158. Statement only. For transverse divisors meeting at a point
-- on a surface, the iterated normal bundles identify canonically with its tangent
-- plane. The two iterated specializations are canonically isomorphic.
-- For complementary tangent lines the normal to either line is the
-- other line, and their direct sum recovers the tangent plane.
#check Submodule.quotientEquivOfIsCompl
#check Submodule.prodEquivOfIsCompl
-- The normal circuits commute in the constant transverse logarithmic
-- model. Commutation of specialization on arbitrary connections remains.
#check commutingResidues_turn_commute

/-! ### 6.4. Complex-analytic modular functors -/

-- Definition 6.4.1 · pp. 158–159. For a semisimple abelian ℂ-linear category and a
-- symmetric gluing object R, assign to each finite label set and decoration a finite-rank
-- regular-singular flat bundle. Disjoint union tensors blocks; sewing identifies insertion
-- of R with clutching pullback of specialization. Inserting the vacuum pulls blocks back
-- along forgetting a mark. These isomorphisms are natural, permutation-equivariant and
-- compatible with one another, and the twice vacuum-labeled sphere has fiber ℂ.
-- Theorem 6.4.2 · p. 159. Statement only. Topological and complex-analytic extended
-- modular functors are equivalent, including their gluing and vacuum data.
-- Remark 6.4.3 · p. 160. Approaching a separating node gives the factorization into blocks
-- of the two components with the two entries of the gluing object at the preimages.
-- With a finite set of simple labels, the resulting fiber dimension is
#check sewing_finrank
-- Corollary 6.4.4 · p. 160. Statement only. A modular category with p⁺/p⁻=1 gives
-- blocks Hom(𝟙,W₁⊗⋯⊗Wₙ) on the standard sphere, with twist and braiding given by
-- transport. Conversely the functor yields a weakly ribbon category, modular with
-- p⁺/p⁻=1 when rigid. EGNO supplies the nonsingularity predicate.
#check surfaceBlock
#check surfaceBlock_verlinde
-- The braid action on tensor powers satisfies the Artin relations. On
-- the vacuum torus, equality of the two Gauss sums removes the anomaly.
#check ArtinBraid.action
-- On a colored disk block each disk twist has period dividing the
-- ribbon twist level, as required for the proposed local monodromy.
#check Frobenius.BraidPadding.colored_twist_period
#check vacuumTorus_zeroCharge
#check RibbonStructure.IsModular
-- Remark 6.4.5 · p. 160. Putting the dual of W at infinity identifies these blocks with
-- Hom(W,W₁⊗⋯⊗Wₙ), with tangent −∂_(1/z) at infinity.
#check blockWithDualAtInfinity

/-! ### 6.5. Example: Drinfeld's category -/

-- p. 161. For finite-dimensional simple 𝔤, κ∉ℚ and finite-dimensional modules Wᵢ,
-- take diagonal invariants in ⨂Wᵢ and equip the trivial bundle with the KZ connection.
-- The tangent-coordinate terms are −Dⱼ dvⱼ/(2κvⱼ).
#check LieModule.maxTrivSubmodule
-- The three-point ordinary KZ system in the real chamber is developed in §1.4.
#check IsThreePointKZSolution
-- Lemma 6.5.1 · p. 161. The algebraic three-point term in the KZ curvature vanishes by
-- the infinitesimal braid relation for the split Casimir. On configurations of
-- distinct points this gives zero coordinate curvature for symmetric residues
-- satisfying the braid and disjointness relations. Permutation equivariance
-- and the unique PSL₂(ℂ)-invariant extension through infinity remain open.
#check CatLib.LieTheory.splitCasimir_infinitesimal_braid
#check LieTheory.KZ.curvature_zero
-- Remark 6.5.2 · p. 162. With one decorated mark fixed at infinity the remaining affine
-- configurations are taken modulo translations. The inherited KZ connection agrees
-- with the preceding one on invariants.
-- Theorem 6.5.3 · pp. 162–164. Statement only. The extension has logarithmic singularities
-- along the boundary and obeys gluing. The sewing map sums contraction of Vλ with Vλ*
-- over dominant weights λ, on the invariant tensors of the two components. The
-- nonresonance argument for Casimir residues is checked below.
#check rationalResidues_nonresonant
-- Each finite-dimensional factor supplies a basis-independent sewing
-- tensor annihilated by the diagonal Lie action.
#check sewingTensor_eq_sum
#check sewingTensor_lie_zero
-- Proposition 6.5.4 · p. 164. Statement only. The resulting weakly rigid tensor
-- structure is the Drinfeld structure of §1.4 and in particular is rigid.

/-! ### 6.6. Twisted D-modules -/

-- Definition 6.6.1 · p. 165. An extension O ↪ A ↠ Θ of vector fields respects brackets;
-- the image of 1 is central, the anchor differentiates coefficients in [a,fb], and
-- functions act on modules by ordinary multiplication. On an open set the Leibniz rule is
#check LieRinehartRing.leibniz_smul_right
-- Remark 6.6.2 · p. 165. These Atiyah algebras are Lie algebroids. The defect of a
-- local splitting from preserving brackets is a function-valued Lie algebra 2-cocycle.
#check LieAlgebra.Extension.twoCocycleOf
-- Examples 6.6.3 · p. 165. The trivial extension has bracket ([X,Y], Xg−Yf).
-- First-order operators on a line bundle form such an extension. Scaling the cocycle
-- by k realizes the extension for the formal kth power of that line.
#check LieAlgebra.Extension.ofTwoCocycle
-- Definition 6.6.5 · p. 166. A twisted differential-operator sheaf is locally the
-- pair (D,O↪D); its modules are twisted D-modules.
-- Lemma 6.6.6 · p. 166. Statement only. Taking first-order operators and forming the
-- enveloping algebra modulo identification of the two copies of functions are inverse
-- equivalences between twisted operator sheaves and extensions of Θ.
-- Example 6.6.7 · pp. 166–167. Differential operators on L correspond to its first-order
-- extension. Scaling that extension defines D_{L^k} for any complex exponent. Local
-- regular singularity and specialization carry over because the twist is locally trivial.

/-! ### 6.7. Complex modular functors with central charge -/

-- (6.7.1) · p. 167. det V is its highest exterior power; the determinant of a finite
-- complex tensors the determinant of each term with sign (−1)^degree, taking the dual
-- in odd degrees. Mathlib constructs a basis of the exterior power from a basis of V.
#check Module.Basis.exteriorPower
-- Lemma 6.7.2 · p. 167. Statement only. A quasi-isomorphism of bounded complexes of
-- vector bundles induces an isomorphism of their determinant lines.
-- On homology in each degree Mathlib provides the induced isomorphism.
-- The alternating determinant comparison for complexes is still needed.
#check isoOfQuasiIsoAt
-- Degreewise isomorphisms on cohomology give the map on the full tensor of
-- even determinants and the dual tensor of odd determinants. Comparing
-- this tensor canonically with the determinant of the terms is still open.
#check gradedDeterminantEquiv
-- Remark 6.7.3 · p. 168. The determinant normally includes a parity recording signs.
-- Definition 6.7.4 · p. 168. For π:C→S set Q=det Rπ_*O_C. On a smooth connected
-- fiber this is the dual of det H¹(C,O_C), canonically trivial in genus zero.
-- Proposition 6.7.5 · p. 168. Statement only. Pulling the boundary determinant line
-- back under clutching identifies it canonically with the determinant of the normalization.
-- Definition 6.7.6 · p. 169. Charge a replaces flat block bundles in Definition 6.4.1
-- by D_{Q^(−a)}-modules. On Q minus its zero section they have fiber monodromy exp(2πia).
-- Theorem 6.7.7 · p. 170. Statement only. For a smooth connected curve the fundamental
-- groupoid of real Lagrangians in H₁(C,ℝ) identifies with that of the punctured line Q_C²
-- in positive genus. In genus zero §5.7 gives the one-object groupoid with automorphisms ℤ.
-- Theorem 6.7.8 · p. 170. Statement only. The space of complex structures J on a real
-- symplectic V for which ω(·,J·) is symmetric positive definite is contractible.
-- Proposition 6.7.10 · pp. 170–171. Statement only. The punctured squared determinant
-- over that space, each of its punctured fibers, and the Lagrangian Grassmannian have
-- canonically equivalent fundamental groupoids in positive dimension, with the preceding
-- convention for dimension zero.
-- Example 6.7.11 · p. 171. In genus one the real Lagrangians form ℝP¹ ≅ S¹; squaring
-- a determinant representative removes the choice of sign.
-- Theorem 6.7.12 · p. 171. Statement only. A topological modular functor of multiplier
-- K and a complex modular functor of charge a are equivalent for K=exp(πia).
#check exists_chargeMultiplier_iff
#check chargeMultiplier_eq_iff
-- The generator condition determines the action at all integer windings
-- and computes the projective factor of a product in any local section.
#check central_charge_iff
#check charge_section_product
-- Corollary 6.7.13 · p. 171. Statement only. Each complex modular tensor category gives
-- a complex modular functor with exp(πia)=p⁺/p⁻. Conversely the functor yields weak
-- ribbon structure, modular with that ratio under rigidity. EGNO computes both sums
-- by evaluating the same expression at twists and inverse twists.
#check modularGaussSum
-- Squaring the normalized surgery anomaly removes the choice of square
-- root. Its additive charges form a single coset of the even integers.
#check surgeryAnomaly_square
#check charge_of_surgery
-- Every sixth root of that ratio has finite order. The multiplier of
-- the central extension therefore has finite order as well.
theorem charge_multiplier_torsion {C : Type*} [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
    {a : ℂ} (ha : chargeMultiplier a =
      FusionCenter.positiveGaussSum ℂ r / FusionCenter.negativeGaussSum ℂ r) :
    IsOfFinOrder (chargeMultiplier a) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (chargeMultiplier a) (show 0 < 6 by decide)
  rw [← hz]
  exact (FusionCenter.anomaly_isOfFinOrder ℂ r hm (hz.trans ha)).pow
#check charge_multiplier_torsion
-- For a modular input the product is the nonzero global dimension.
-- Thus the ratio is nonzero and admits an additive charge as above.
#check FusionCenter.positive_mul_negativeGaussSum
#check FusionCenter.ribbonGlobalDimension_ne_zero_over
-- (6.7.10) · p. 171. For rational conformal field theories the announced relation is
-- a=c/2 and hence K=exp(πic/2). Chapter 7 establishes the WZW case.

end Chapter06

end books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors
