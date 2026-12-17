/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 22:46:54 +08:00
-/
module

public import CatLib.ModularFunctor.SurfaceInvariants
public import CatLib.ModularFunctor.SolidTorus
public import CatLib.ModularFunctor.CollarGluing
public import CatLib.ModularFunctor.SurfaceBlocks
public import CatLib.ModularFunctor.HandleBlocks
public import CatLib.ModularFunctor.TorusSurgery
import CatLib.ModularFunctor.HandleMeridian
import CatLib.FusionCategory.Center.PivotalGaussSums
import CatLib.FusionCategory.Frobenius.DirectedBraids
import Mathlib.Tactic.FinCases
public import CatLib.ModularFunctor.VacuumTorus
public import CatLib.ModularFunctor.FrobeniusCorrelators
public import CatLib.Modular.ProjectiveActionOver
public import CatLib.CategoryTheory.Monoidal.Duality.WeakRigidity
public import CatLib.CategoryTheory.CoherentFamily
public import CatLib.TensorCategory.Module.ModuleBraided
public import CatLib.TensorCategory.Ribbon.Basic
public import Mathlib.CategoryTheory.Endomorphism

/-! # Chapter 4. 3-Dimensional Topological Quantum Field Theory

Throughout the chapter manifolds are compact and oriented. A bar reverses orientation.
The numerical normalization matters: the empty surgery link has value `D⁻¹`.
-/

namespace books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors

open CatLib.ModularFunctor
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib
open scoped MonoidalCategory

section Chapter04

/-! ## 4.1. Invariants of 3-manifolds -/

-- Lemma 4.1.1 · p. 71. Identify one boundary component of each manifold using an
-- orientation-reversing homeomorphism f. Part (ii) is the homeomorphism below for
-- the pushout of the boundary inclusions. Statement only for (i), (iii): the quotient
-- is an oriented manifold, and its homeomorphism type depends only on the isotopy class of f.
#check gluingHomeomorph
-- With a collar presented as a product attached to a core, an isotopy on the
-- outer boundary extends by the identity on the core and gives the gluing comparison.
#check collaredBoundaryExtension
#check gluingHomeomorphOfCollarIsotopy

-- Examples 4.1.2 · p. 72. Statement only. Two solid tori glued meridian to meridian
-- give S² × S¹; interchanging meridian and longitude gives S³. General gluings give lens spaces.

-- Theorem 4.1.3 · pp. 72–73. Statement only. The action on H₁ identifies the oriented
-- torus mapping class group with SL₂(ℤ). Both −I and [[1,k],[0,1]] extend over the
-- solid torus. The checked expression gives the integer matrix of the meridional twist.
#check SolidTorus.shear
#check SolidTorus.shear_boundary
#check SolidTorus.reversal
#check SolidTorus.reversal_boundary
#check standardTorusRelations
#check ModularGroup.coe_T_zpow

-- Preserving the meridian line means the lower left entry vanishes.
-- The determinant then forces exactly the two kinds of extensions above.
open scoped MatrixGroups in
theorem meridian_stabilizer (g : SL(2, ℤ)) (h : g 1 0 = 0) :
    ∃ n : ℤ, g = ModularGroup.T ^ n ∨ g = -(ModularGroup.T ^ n) := by
  have hd := g.det_coe
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at hd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨g 0 1, Or.inl ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, ha, hb, h]
  · refine ⟨-g 0 1, Or.inr ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, ha, hb, h]
#check meridian_stabilizer

-- Theorem 4.1.4 · pp. 73–74. The standard integral matrices satisfy the two relations.
-- A pair in any group satisfying them extends uniquely to a homomorphism from SL₂(ℤ).
#check SpecialLinearGroup.SL2Z_generators
#check standardTorusRelations
#check CatLib.ModularGroupPresentation.existsUnique_hom

-- Definition 4.1.5 · p. 74. Surgery removes open tubular neighborhoods of a link in
-- S³ and attaches standard solid tori by the prescribed boundary identifications.
-- Theorem 4.1.6 · p. 74. Statement only. Every connected closed oriented 3-manifold
-- has such a link presentation.
-- Definition 4.1.7 · p. 74. For a directed framed link, attach by αᵢ ↦ −β, βᵢ ↦ α,
-- using the meridian and the longitude specified by the framing. Write M_L for the result.
-- Lemma 4.1.8 · pp. 74–75. Statement only. Reversing directions on components preserves M_L.
-- In meridian and longitude coordinates reversal inverts both circles.
-- This proves the homeomorphism of the resulting fillings with an arbitrary
-- exterior. The geometric identification of the framed coordinates remains.
open CategoryTheory.Limits in
noncomputable def reverseFilling (N : TopCat) (j : TopCat.of (Circle × Circle) ⟶ N) :
    let i : TopCat.of (Circle × Circle) ⟶
        TopCat.of (Metric.closedBall (0 : ℂ) 1 × Circle) :=
      TopCat.ofHom ⟨fun p => SolidTorus.boundary p.1 p.2, by unfold SolidTorus.boundary; fun_prop⟩
    let h : TopCat.of (Circle × Circle) ≅ TopCat.of (Circle × Circle) :=
      TopCat.isoOfHomeo (Homeomorph.inv (Circle × Circle))
    (pushout i (h.hom ≫ j) : TopCat) ≃ₜ (pushout i j : TopCat) := by
  intro i h
  refine gluingHomeomorph i j h (TopCat.isoOfHomeo SolidTorus.reversal) ?_
  apply ConcreteCategory.hom_ext
  intro p
  exact SolidTorus.reversal_boundary p.1 p.2
#check reverseFilling
-- Theorem 4.1.9 · p. 75. Statement only. Framed links suffice to present all connected
-- closed oriented 3-manifolds.
-- Examples 4.1.10 · p. 75. Statement only. The empty link, the zero-framed unknot,
-- and the +1-framed unknot produce S³, S² × S¹, and S³ respectively.

-- Theorem 4.1.11 (Kirby calculus) · p. 75. Statement only. Two links give oriented
-- homeomorphic surgery manifolds iff Kirby–Fenn–Rourke moves and their mirror moves
-- relate the links up to framed isotopy (the disk can meet zero or more strands).
-- Theorem 4.1.12 (Reshetikhin–Turaev) · pp. 75–76. The two signed blow-up factors in
-- (4.1.2) cancel by the categorical Gauss sum identity. Independence of the link
-- presentation still requires the ribbon-link evaluation and its handle-slide identity.
#check surgeryScalar
#check CatLib.FusionCenter.surgeryScalar_blowup

-- Examples 4.1.13 · p. 76. With the evaluations from §3.1, the empty presentation and
-- the zero-framed unknot give τ(S³) = D⁻¹ and τ(S² × S¹) = 1.
example {k : Type*} [Field k] (D a : kˣ) : surgeryScalar D a 0 0 1 = (D : k)⁻¹ := by
  simp [surgeryScalar]
example {k : Type*} [Field k] (D a : kˣ) : surgeryScalar D a 1 0 ((D : k) ^ 2) = 1 := by
  simp [surgeryScalar, pow_two, mul_assoc]

-- Remark 4.1.14 · p. 76. Split union of surgery links yields connected sum. Under this
-- topological identification, the scalar identity gives τ(M₁#M₂) = D τ(M₁)τ(M₂).
#check surgeryScalar_split
-- Theorem 4.1.15 · p. 76. Statement only. Every connected closed oriented manifold
-- with a colored ribbon link admits a surgery presentation Ω ∪ L. Two presentations
-- agree iff related by the colored Kirby moves, whose moving annulus belongs to L.
-- Theorem 4.1.16 · p. 76. Statement only. Replacing F⁻¹(L) by F⁻¹(Ω ∪ L) in (4.1.2)
-- gives an invariant of the manifold together with its embedded colored ribbon link.
-- The signed blow-up calculation in 4.1.12 allows an arbitrary unnormalized scalar
-- and therefore also applies to a split unknot disjoint from the colored component.
#check FusionCenter.surgeryScalar_blowup
-- A normalized untwisted Kirby loop projects any open color onto its vacuum summands.
-- This controls encircling a colored strand. General colored handle slides remain geometric.
#check kirbyVacuumProjector_on_simple
#check kirbyVacuumProjector_idempotent
-- Directed algebraic ribbon diagrams close by iterated partial traces
-- of framed braids. Invariance under geometric Kirby moves is still needed.
#check Frobenius.Alexander.directed_closure

/-! ## 4.2. Topological quantum field theory -/

-- Definition 4.2.1 · pp. 76–77. A (d+1)-TQFT assigns finite-dimensional spaces to
-- closed d-manifolds N, vectors in τ(∂M) to (d+1)-manifolds, and isomorphisms to
-- boundary homeomorphisms. Orientation reversal dualizes, ∅ has space k, and disjoint
-- unions tensor. Homeomorphisms transport vectors, gluing contracts the two paired
-- spaces, and the cylinder is the identity. The printed axiom (iv) identifies the
-- sphere space with k and the ball vector with 1.
-- Remark 4.2.2 · pp. 77–78. Disjoint union respects symmetry, associators and unitors.
-- Reversal takes a map to its inverse dual. Ingredient for the monoidal compatibilities:
#check Functor.Braided
-- A closed manifold gives a scalar. Gluing cobordisms composes their linear maps;
-- gluing the two ends of I × N gives τ(S¹ × N) = dim τ(N) by the trace calculation.
#check LinearMap.trace_id

-- Theorem 4.2.3 · p. 78. Statement only for the topological step: gluing mapping
-- cylinders yields functorial maps depending only on isotopy classes.
#check Functor.map_comp
-- A boundary isotopy gives a homeomorphism of the cylinders, fixed on
-- their incoming end and equal to the specified map on the outgoing end.
theorem cylinder_isotopy (S : TopCat) (h : unitInterval → S ≃ₜ S)
    (fwd : Continuous fun p : unitInterval × S => h p.1 p.2)
    (bwd : Continuous fun p : unitInterval × S => (h p.1).symm p.2)
    (atZero : h 0 = Homeomorph.refl S) :
    ∃ e : (unitInterval × S) ≃ₜ (unitInterval × S),
      (∀ x : S, e (0,x) = (0,x)) ∧ (∀ x : S, e (1,x) = (1,h 1 x)) := by
  refine ⟨collarIsotopy S h fwd bwd, ?_, fun _ => rfl⟩
  intro x
  change ((0 : unitInterval), h 0 x) = _
  rw [atZero]
  rfl
#check cylinder_isotopy
-- Corollary 4.2.4 · p. 78. Once τ is a functor on that groupoid, restriction to the
-- automorphisms of N gives the representation of its mapping class group.
#check Functor.mapAut

/-! ## 4.3. 1 + 1 dimensional TQFT -/

-- Theorem 4.3.1 · pp. 79–81. Statement only. Oriented 2D TQFTs correspond to finite
-- dimensional commutative unital Frobenius algebras. The circle gives A, the two
-- orientations of the disk give the unit and trace, and the pair of pants multiplies.
-- Here the theorem uses the usual 2D axioms: imposing 4.2.1(iv) literally at d = 1
-- would also require A ≅ k. The checked implication gives the nondegenerate trace form.
#check Coalgebra.IsFrobenius.nondegenerate_compr₂_mul_counit
-- For a connected surface, insert μΔ(1) per handle and pair the product of the
-- boundary inputs with the counit. These correlators obey both kinds of sewing.
#check surfaceCorrelator_separating
#check surfaceCorrelator_nonseparating

-- Lemma 4.3.2 · p. 80. Statement only. Disjoint interior circles cut any compact
-- oriented surface with boundary into disks, cylinders and pairs of pants.
-- Lemma 4.3.3 · p. 81. Statement only. Any two such cuttings differ by isotopy and
-- the four elementary replacements (i)–(iv) pictured on this page.
-- Remark 4.3.4 · p. 81. The trace-adjoint coproduct satisfies
-- Δ(ab) = (a ⊗ 1)Δ(b) = (1 ⊗ b)Δ(a). EGNO expresses these as bimodule equations.
#check IsFrobeniusAlgebraObject
-- Example 4.3.5 · pp. 81–82. For A = (X → k), the functions on a finite set X,
-- tr sums the values. The pairing separates points and Δ(δₓ) duplicates δₓ.
-- A connected surface with n outgoing circles has value ∑ₓ δₓ⊗⋯⊗δₓ in every genus.
#check finiteSetTrace_separates
#check comul_delta

/-! ## 4.4. 3D TQFT from MTC -/

-- Definition 4.4.1 · pp. 82–83. Each marked point carries a nonzero tangent vector,
-- signed object label and boundary orientation. A marked 3-manifold contains a partially
-- colored ribbon tangle; only annular components may be uncolored. Strand ends induce
-- the boundary markings. Reversal negates signs and tangent directions and reverses strands.
-- Remark 4.4.2 · p. 83. Excising ribbon tubes replaces markings by framed, colored corners.
-- Theorem 4.4.3 (Turaev) · p. 83. Statement only. An MTC with p⁺/p⁻ = 1 produces a
-- C-extended 3D TQFT extending the closed colored RT invariants.
#check RibbonStructure.IsModular
-- The surgery blow-up factor and the dimension of the candidate surface block are checked.
#check FusionCenter.surgeryScalar_blowup
#check surfaceBlock_verlinde
-- The anomaly-free generators act linearly on the categorical torus block Hom(𝟙,H).
#check vacuumTorus_zeroCharge
-- The two center Gauss sums coincide even for the more general balanced
-- twists induced by pivotal structures. The ribbon case uses a spherical input.
#check FusionCenter.pivotal_center_gaussSum
-- Remark 4.4.4 · p. 83. Statement only (Funar [Fu]).
-- A multiplicative complex invariant of connected sums taking conjugate values under
-- reversal comes from an essentially unique unextended TQFT, in the cited formulation.

-- Construction (4.4.1)–(4.4.5) · pp. 83–87. A signed label contributes W or W*,
-- each handle contributes H = ⨁ᵢ Vᵢ ⊗ Vᵢ*, and τ(Σₜ) = Hom(𝟙,Wₜ). This specialization
-- puts all handles before the labels. The opposite orientation reverses the word and
-- dualizes labels; the duality pairing has prefactor D⁻ᵍ and weight dᵢ⁻¹ for a handle
-- summand. Compatible changes of parameterization identify all the resulting spaces.
#check surfaceBlock
#check handleObject
#check surfaceBlock_verlinde
#check CoherentFamily.coverEquivalence
-- The surgery construction caps boundary components with standard handlebodies.
-- A special link has coupons for caps, returning arcs for handles and uncolored
-- annuli for surgery. Evaluation against all cap vectors determines the boundary vector.
-- Remark 4.4.5 · p. 87. The unmarked torus has a projective SL₂(ℤ)-action on simple
-- labels, with the categorical S-matrix and inverse ribbon twist as generators in
-- CatLib's convention. General anomalous gluing and the actions in higher genus remain open.
#check CatLib.FusionCenter.exists_ribbonProjectiveRepresentation_over

/-! ## 4.5. Examples -/

-- Example 4.5.1 · pp. 87–88. The operator of a tangle T on Hom(𝟙,W_bottom)
-- postcomposes with F⁻¹(T). This checks the action on two consecutive tangle maps.
example {C : Type*} [Category* C] [MonoidalCategory C] {U V W : C}
    (φ : 𝟙_ C ⟶ U) (f : U ⟶ V) (g : V ⟶ W) : (φ ≫ f) ≫ g = φ ≫ (f ≫ g) :=
  Category.assoc φ f g
-- Example 4.5.2 · p. 88. For a ball with outgoing ends only, its vector is
-- F⁻¹(T) : 𝟙 ⟶ Wₜ. A shell containing a tangle acts by postcomposition as above.
-- Example 4.5.3 · p. 89. The handle vacuum projects to coevaluation in the tensor-unit
-- summand and to zero in all other summands. Identifying it with the solid-torus
-- bordism requires the RT functor of 4.4.3.
#check handleVacuum_π_unit
#check handleVacuum_π_ne
-- Remark 4.5.4 · p. 89. The algebraic state of a genus-g handlebody is the tensor
-- product of g copies of this vacuum. Its bordism interpretation depends on 4.4.3.
#check handlebodyState
-- Example 4.5.5 · pp. 89–90. Statement only. On the once-marked torus the geometric
-- S acts on Hom(W,H) by the S_W of Theorem 3.1.17.
-- The algebraic vacuum torus carries the projective representation on simple labels.
#check FusionCenter.exists_ribbonProjectiveRepresentation_over
-- The coevaluation lines of the handle give simple-label coordinates on Hom(𝟙,H).
-- They transport the normalized Hopf-link matrix to this space in the vacuum case.
#check vacuumTorusCoordinates
#check vacuumTorus_zeroCharge
-- On the simple puncture block the three handle identities give the
-- projective action and its fourth power. The geometric S is still required.
#check punctured_torus
#check meridian_on_block
-- Example 4.5.7 · p. 90. Statement only. Surgery on the special link of Fig. 4.15
-- presents the cylinder on a one-marked torus and gives the identity on Hom(W,H).
-- Example 4.5.8 · pp. 90–91. The adjacent exchange of marked points on the sphere
-- acts by the categorical braiding on exactly those tensor factors. The morphism is:
#check BraidedCategory.braiding

end Chapter04
end books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors
