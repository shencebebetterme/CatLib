/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 22:50:21 +08:00
-/
module

public import CatLib.ModularFunctor.SurfaceBlocks
public import CatLib.ModularFunctor.SewingCoherence
public import CatLib.ModularFunctor.VacuumTorus
public import CatLib.ModularFunctor.SewingMatrices
public import CatLib.ModularFunctor.TorusCubic
import CatLib.FusionCategory.Frobenius.ThreeActions
import CatLib.FusionCategory.Frobenius.DiskCentral
import CatLib.FusionCategory.Frobenius.DiskCommute
import CatLib.FusionCategory.Frobenius.BlockSlide
import CatLib.FusionCategory.Frobenius.AssociateMotion
import CatLib.FusionCategory.Frobenius.HochschildRotation
import CatLib.FusionCategory.Frobenius.TwistSlide
import CatLib.FusionCategory.Indicators.HigherRotationIndicator
import CatLib.Modular.WZW.ModularRelation
import Mathlib.GroupTheory.SemidirectProduct
public import CatLib.CategoryTheory.LabeledFibers
public import CatLib.CategoryTheory.Semisimple.CompositionSewing
public import CatLib.CategoryTheory.Monoidal.Duality.WeakContraction
public import CatLib.CategoryTheory.Monoidal.Duality.UnitChannel
public import CatLib.ModularFunctor.HandleBlocks
public import CatLib.Modular.ProjectiveActionOver
public import CatLib.CategoryTheory.Semisimple.FiniteFunctorAdjoint
public import CatLib.CategoryTheory.Semisimple.SupportedFunctor
public import CatLib.CategoryTheory.Monoidal.Duality.WeakRigidity
public import CatLib.ModularFunctor.SurfaceInvariants
import CatLib.ModularFunctor.TorusExtension
import CatLib.ModularFunctor.RationalTorus
public import CatLib.CategoryTheory.CoherentFamily
public import CatLib.FusionCategory.Grothendieck.FusionDuality
public import CatLib.Modular.Basic
public import CatLib.TensorCategory.Ribbon.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.CategoryTheory.Endomorphism
import CatLib.LinearAlgebra.LagrangianLift
import CatLib.TensorCategory.Pivotal.SemisimpleTraces
import Mathlib.Logic.Equiv.Sum
public import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-! # Chapter 5. Modular Functors

In this chapter τ is a vector space attached to an oriented surface and its boundary
labels. Cutting a surface decomposes this space into summands indexed by the labels
on the cuts. The problem is to compare different cuttings of the same surface.
-/

namespace books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors

open CatLib.ModularFunctor
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib
open scoped MonoidalCategory

section Chapter05

/-! ## 5.1. Modular functors

The supplied scan omits printed p. 94 and repeats p. 96. The end of 5.1.1 and entries
5.1.2–5.1.5 on the missing leaf are reconstructed from the authors' May 2000 preliminary
Chapter 5 (https://www.math.stonybrook.edu/~kirillov/tensor/tensor.html); the printed
discussion resumes in the middle of 5.1.5 on p. 95.
-/

-- Definition 5.1.1 · pp. 93–94. A topological d-dimensional modular functor is a
-- symmetric monoidal assignment of spaces to oriented closed d-manifolds. Maps are
-- induced by oriented homeomorphisms modulo isotopy; the sphere and ∅ have space k.
#check Functor.Braided
-- Remark 5.1.2 · p. 94. Restricting a (d+1)-TQFT to its d-manifolds gives a unitary
-- modular functor: orientation reversal identifies τ(N̄) with the dual of τ(N).
-- Definition 5.1.3 · p. 94. Γ is the groupoid of those manifolds and isotopy classes.
-- Γ(N) = Aut(N); a functor on Γ acts on the space τ(N) by a group homomorphism.
#check Functor.mapAut
-- Theorem 5.1.4 (Dehn) · p. 94. Statement only. Twists about simple closed curves
-- generate the mapping class group of a connected closed oriented surface.
-- In the integral homology model for genus one, two transverse twists
-- generate. Their product in the order ABA is S⁻¹.
open ModularGroup Subgroup in
theorem transverse_twists :
    Subgroup.closure {T, S * T * S⁻¹} = ⊤ := by
  have h : T * (S * T * S⁻¹) * T = S⁻¹ := by decide
  apply top_unique
  rw [← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  have a : T ∈ Subgroup.closure {T, S * T * S⁻¹} := Subgroup.subset_closure (by simp)
  have b : S * T * S⁻¹ ∈ Subgroup.closure {T, S * T * S⁻¹} := Subgroup.subset_closure (by simp)
  rintro x (rfl | hx)
  · have hm := mul_mem (mul_mem a b) a
    rw [h] at hm
    exact inv_mem_iff.mp hm
  · exact (Set.mem_singleton_iff.mp hx).symm ▸ a
#check transverse_twists
-- Example 5.1.5 · pp. 94–95. Γ₁ ≅ SL₂(ℤ). In its presentation on s,t the cubic
-- relation alone implies s²t = ts². Meridian and longitude twists also generate it.
#check square_commutes_of_torus_relation
#check CatLib.ModularGroupPresentation.existsUnique_hom
-- Definition 5.1.6 · p. 95. An extended surface has one oriented circle parameterization
-- per boundary component; genus is calculated after capping. On reversal use the
-- opposite circle orientation in the parameterization. Maps respect parameterizations.
-- Definition 5.1.7 · p. 95. Teich is the extended-surface groupoid modulo isotopy;
-- Γg,n denotes its automorphism group, Γ′g,n the kernel of the boundary permutation.
-- Twists generate the pure group; adding boundary exchanges generates the full group.
-- Proposition 5.1.8 · p. 96. Statement only. The following two descriptions and
-- the parameterized boundaries of 5.1.6 give equivalent groupoids, compatibly with reversal.
-- Definition 5.1.9 · p. 96. Mark one point per boundary circle; reversal fixes each mark.
-- Definition 5.1.10 · p. 96. Cap the circles, mark their centers with nonzero tangent
-- vectors, and negate the vectors when reversing orientation.
-- Example 5.1.11 · p. 96. Statement only. Γ₁,₁ has presentation ⟨s,t | (st)³=s²⟩;
-- s² is central and s⁴ is the inverse boundary twist.
#check square_commutes_of_torus_relation
-- Substitution u=t⁻¹ and v=tst converts the cubic presentation to the three-strand braid relation.
#check torusBraidGenerators
-- The corresponding half twist s=uvu squares to the full three-strand twist.
#check Frobenius.External.Three.half_full
#check Frobenius.Disk.full_central
-- Example 5.1.12 · p. 97. Statement only. Compactly supported mapping classes of the
-- plane with n tangent-marked points form the framed braid group ℤⁿ ⋊ Bₙ, with the
-- braid permuting coordinates.
-- Conjugating the integral frame rotations by an ordinary braid permutes
-- them by its endpoint permutation. The full disk twist acts trivially on them.
open ArtinBraid in
def frameAction (n : ℕ) : GroupOn n →* MulAut (Fin n → Multiplicative ℤ) where
  toFun b :=
    { toFun := fun x i => x ((endpointPerm n b)⁻¹ i)
      invFun := fun x i => x (endpointPerm n b i)
      left_inv := by intro x; ext i; simp
      right_inv := by intro x; ext i; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by ext x i; simp
  map_mul' := by intros; ext x i; simp

abbrev FramedBraids (n : ℕ) :=
  (Fin n → Multiplicative ℤ) ⋊[frameAction n] ArtinBraid.GroupOn n

open ArtinBraid SemidirectProduct in
theorem braid_moves_frames {n : ℕ} (b : GroupOn n) (x : Fin n → Multiplicative ℤ) :
    (inr b * inl x * inr b⁻¹ : FramedBraids n) =
      inl (fun i => x ((endpointPerm n b)⁻¹ i)) :=
  (inl_aut (φ := frameAction n) b x).symm
#check braid_moves_frames
#check Frobenius.BraidPadding.full_pure

-- Definition 5.1.13 · pp. 97–98. A C-extended modular functor assigns polylinear
-- finite-dimensional spaces τ(Σ;Wα), functorial under isotopy classes and monoidal
-- under disjoint union. Fix a symmetric R = ⨁ᵢ Aᵢ ⊠ Bᵢ in Ind(C ⊠ C). Sewing α to β
-- identifies ⨁ᵢ τ(Σ;Wα′,Aᵢ,Bᵢ) with τ(Σ_glued;Wα′). Sewing respects disjoint union,
-- is symmetric in α,β via R, and commutes for disjoint pairs; τ(S²) = k.
-- Remark 5.1.14 · p. 98. A bijection from the boundary set to a finite set S
-- reindexes the functor; changing S acts by the inverse relabeling.
-- Definition 5.1.15 · p. 98. Nondegeneracy requires each label V to appear in some
-- nonzero block τ(Σ;V,…). The printed “any object V” requires V ≠ 0: polylinearity
-- makes every block with a zero insertion zero. Testing on simples suffices here.
-- Definition 5.1.16 · p. 99. A unitary MF has natural duality τ(Σ̄) ≅ τ(Σ)*,
-- compatible with homeomorphisms and disjoint union. Under gluing its pairing is the
-- sum of the component pairings with nonzero weights aᵢ, as in (5.1.4).

/-! ## 5.2. The Lego game -/

-- Definition 5.2.1 · p. 99. A parameterization is a system of disjoint marked cuts
-- and identifications of the complementary components with the standard holed spheres
-- S₀,ₙ, up to isotopy. An ordered star graph on each sphere encodes its identification.
-- Moves (5.2.2)–(5.2.9) · pp. 100–104. Z cyclically rotates the holes, B exchanges
-- the last two on S₀,₃, and F removes a separating cut between distinct spheres.
-- Generalized F and B allow arbitrary distinguished edges or blocks of adjacent holes.
-- MF1: Zⁿ = 1. MF2: exchanging the two sides gives the same rotated fusion.
-- MF3: successive fusions along a chain commute. MF4: disjoint moves commute.
-- MF5: attaching a cylinder commutes with each move. MF6: braiding a block of two
-- holes across another hole factors into the two exchanges, in either direction.
-- MF7: the two boundary twists on the annulus agree.

-- Theorem 5.2.3 · p. 104. Statement only. For genus zero the complex with
-- parameterizations as vertices, Z,B,F as edges and MF1–MF7 as 2-cells is connected
-- and simply connected. In a space with that property there is precisely one path
-- class between any two parameterizations.
#check simply_connected_iff_unique_homotopic
-- In the disk braid presentation, disjoint packet moves commute (MF4)
-- and crossing a union of two packets factors through the two crossings
-- (MF6). This checks the braid relations without identifying the move complex.
#check Frobenius.Disk.front_back
#check Frobenius.Disk.Intervals.roll_add
-- On the two-point ribbon block the boundary twists coincide (MF7).
#check Frobenius.ribbon_slides
-- Example 5.2.4 · p. 104. A boundary twist is performed by inserting a nearby cut,
-- doing the inverse generalized braid in the resulting annulus and fusing the cut.
-- S-move · pp. 104–105. On a one-holed torus it exchanges the old meridional cut
-- with the new one of Fig. 5.11, leaving the rest of the parameterization fixed.
-- Remark 5.2.6 · p. 105. Under the identification with homeomorphisms to S₁,₁ this
-- is composition by s. MF8 imposes S² = Z⁻¹Bα,c₁ and (ST)³ = S²; MF9 identifies the
-- two paths on the twice-holed torus shown in Fig. 5.14, equation (5.2.12).
-- Remark 5.2.7 · p. 107. These attaching paths are loops because their terminal
-- marking and cuts equal their initial ones for the corresponding group relation.
-- Remark 5.2.8 · p. 107. Resolving the generalized S- and B-moves in (5.2.13)
-- recovers MF9 on the two-holed torus.
-- Example 5.2.9 · p. 107. Statement only for the presentation by moves. On the
-- one-holed torus (ST)³ = S², S²T = TS² and S⁴ is the inverse boundary twist.
#check square_commutes_of_torus_relation
#check torusBraidGenerators
-- The two sides of the cubic relation are the full twist in the braid model.
#check Frobenius.External.Three.cube_full
#check Frobenius.External.Three.half_full
-- Theorem 5.2.10 · pp. 107–108. Statement only. In arbitrary genus, adjoining
-- the S-move and relations MF8–MF9 gives a connected and simply connected complex.

/-! ## 5.3. Ribbon categories via the Hom spaces -/

-- Lemma 5.3.1 · p. 108. Additive functors from a semisimple abelian category are exact.
-- A linear functor to finite-dimensional vector spaces, nonzero on only finitely many
-- split simple classes, is naturally Hom(T,–); the classes themselves can be infinite.
-- Applying the same statement to the opposite split semisimple category represents a
-- contravariant functor by Hom(–,T).
-- Once corepresented, transformations F → F′ correspond to arrows X_F′ → X_F.
#check CatLib.Semisimple.exact_of_semisimple
#check CatLib.Semisimple.corepresentable_of_finiteSupport
#check CatLib.Semisimple.corepresentedNatEquiv
#check Functor.CorepresentableBy.uniqueUpToIso
#check Coyoneda.fullyFaithful

-- Definition 5.3.2 · pp. 109–110. Moore–Seiberg data are locally finite n-point block
-- functors, cyclic isomorphisms Z, a symmetric ind-object R, sewing isomorphisms G,
-- and the three-point exchange σ. MS1 requires each simple to occur nontrivially;
-- MS2 normalizes the zero-point functor to identity; MS3 is associativity of sewing;
-- MS4 requires Zⁿ = id; MS5 equates sewings with reversed components after rotation;
-- MS6 gives the hexagon for σ and σ⁻¹; MS7 makes rotation intertwine the two braids
-- on a two-point block. Formula (5.3.3) gives the blocks of a ribbon category.
#check surfaceBlock
-- Proposition 5.3.3 · p. 110. Statement only. From a semisimple ribbon category,
-- take Hom(𝟙,⊗ᵢAᵢ), R = ⨁ᵢ Vᵢ* ⊠ Vᵢ, rotate by double duality, glue by duality and
-- composition, and exchange by braiding. These satisfy all seven MS axioms.
#check tensorLeftHomEquiv
#check RibbonStructure
#check rigidWeakDual
-- In represented blocks sewing through the simple cut is the sum of compositions.
-- It is an isomorphism for a finite split simple-label set.
#check Semisimple.compositionSewEquiv
#check Semisimple.compositionSew_single
-- Rotation on invariants is natural in both blocks, is involutive on
-- pairs, and composes under tensoring. On n equal labels its nth power
-- is the identity (MS4). The full twist computes the balancing correction.
#check Frobenius.Hochschild.pivotalRotation
#check Frobenius.Hochschild.Rotation.tensor
#check cyclicRotationLinear_pow
#check Frobenius.BraidPadding.full_balance
#check Frobenius.ribbon_slides
-- Definition 5.3.4 · p. 111. A weak dual corepresents X ↦ Hom(𝟙,V⊗X). Weak rigidity
-- requires this assignment to give a contravariant equivalence. Applying the Hom
-- equivalence to the identity supplies a coevaluation. Rigidity supplies weak duals.
#check WeakRigidity
#check weakCoevaluation
#check rigidWeakDual
-- Definition 5.3.5 · p. 111. A weakly ribbon category adds braiding and a natural
-- twist compatible with tensor, unit and weak duality, (2.2.8)–(2.2.10).
-- Remark 5.3.7 · p. 111. The authors knew no semisimple abelian weakly rigid category
-- failing rigidity. They do not assert an implication. The question in the book's
-- finite-length semisimple setting has the following Lean formulation.
/-- For a monoidal abelian category `C`, does finite semisimplicity together with
weak rigidity imply the existence of a rigid structure? Remark 5.3.7 raises this
question; no proof is asserted. -/
def SemisimpleWeakRigidityQuestion (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C] :
    Prop :=
  (∀ X : C, IsFiniteSemisimple X) → Nonempty (WeakRigidity C) → Nonempty (RigidCategory C)

-- Theorem 5.3.8 · pp. 111–116. Statement only. The formulas (5.3.3)–(5.3.7)
-- give MS data for any semisimple weakly ribbon category. Conversely every MS datum
-- arises this way; duality and tensor product are recovered by corepresenting blocks.
-- Finite semisimplicity supplies the corepresentability step; rigid duals
-- give the expected representing objects when they already exist.
#check Semisimple.corepresentable
#check rigidWeakDual
#check Semisimple.compositionSewEquiv
-- Lemma 5.3.9 · p. 112. Statement only (MS data). There is an involution i ↦ i*
-- with dim⟨Vᵢ,Vⱼ⟩ = δᵢ,ⱼ* and R ≅ ⨁ᵢ Vᵢ ⊠ Vᵢ*. EGNO proves the involution under
-- the stronger hypothesis that the starting category is already fusion.
#check fusionDualClass_involutive
#check fusionMultiplicity_unit
-- In the finite matrix argument, ABA=A gives the stated involution when the sewing
-- matrix B also has full support. Full support of A alone, as assumed in the printed
-- matrix exercise, is insufficient: A can be all ones with B=diag(1,0).
#check sewingMatrices_eq_involution
#check twoPointSupport_counterexample
-- Lemma 5.3.10 · p. 113. Statement only. All composites of the flattening maps
-- (5.3.10) from a nested tensor word to the flat word agree.
-- Index the internal cuts by a finite set. The induction reduces arbitrary
-- removal orders to the squares for two cuts. Realizing those local squares
-- for the nested and disjoint MS sewing maps remains.
#check Sewing.changeCut
#check Sewing.Composite
#check Sewing.flatten_unique
-- For the structural maps of an already constructed monoidal category, the coherence
-- theorem gives a unique composite in the free monoidal category on the letters.
#check FreeMonoidalCategory.subsingleton_hom
-- Lemma 5.3.11 · p. 114. Statement only. Flattening A ⊗ (𝟙 ⊗ B) and deleting the
-- unit commute in the reconstruction from MS data.
-- Present each comparison as G⁻¹ followed by sewing. A common two-cut
-- refinement gives the triangle once its three sewing orders are identified.
#check Sewing.deleteUnit
-- For structural unitors and associators of an existing monoidal category this is the triangle.
#check MonoidalCategory.triangle
-- Corollary 5.3.12 · p. 114. Statement only for the reconstruction. The
-- unitors obtained from (5.3.13) obey the triangle. Given the two deletion
-- diagrams of 5.3.11 and the definition of the associator by flattening
-- to the common word P, the conclusion uses no monoidal coherence axioms.
theorem triangle_of_flattening {C : Type*} [Category* C] [MonoidalCategoryStruct C]
    (X Y P : C) (l : (X ⊗ 𝟙_ C) ⊗ Y ≅ P) (r : X ⊗ (𝟙_ C ⊗ Y) ≅ P)
    (delete : P ⟶ X ⊗ Y)
    (assoc : (α_ X (𝟙_ C) Y).hom = l.hom ≫ r.inv)
    (left : l.hom ≫ delete = (ρ_ X).hom ▷ Y)
    (right : r.hom ≫ delete = X ◁ (λ_ Y).hom) :
    (α_ X (𝟙_ C) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y := by
  rw [assoc, ← left, ← right, Category.assoc, Iso.inv_hom_id_assoc]
#check triangle_of_flattening
-- Proposition 5.3.13 · pp. 115–116. In a semisimple weakly rigid
-- category with V** ≅ V, project id ⊗ i_Vᵢ : Vᵢ* → (Vᵢ* ⊗ Vᵢ) ⊗ Vᵢ* onto the
-- unit channel of the first pair. The resulting aᵢ : 𝟙 → Vᵢ* ⊗ Vᵢ is nonzero
-- for every i iff the category is rigid.
-- In an already rigid semisimple category, an isomorphism of a simple to its
-- double dual has nonzero left quantum trace (EGNO, Proposition 4.8.4).
#check leftQuantumTrace_ne_zero_of_semisimple
-- When the evaluation and simple endomorphism spaces are one-dimensional, a nonzero
-- choice of unit projection can be normalized iff its projected weak cup is nonzero.
#check WeakRigidity.exists_contraction_iff_projectedCup_ne_zero
-- For the general test, a double-dual identification splits off the unit
-- before any rigidity assumption. Composing the first pair with a
-- projection p onto this summand records the coefficient as an endomorphism
-- of Vᵢ*. A nonzero endomorphism is invertible, so its inverse normalizes p.
-- Conversely, when Vᵢ has a right dual the projection corresponds to p by
-- adjunction. Essential surjectivity of weak duality supplies left duals.
#check WeakRigidity.unitChannel_exists
#check WeakRigidity.projectedCup_ne_zero
#check WeakRigidity.contraction_of_projectedCup
#check WeakRigidity.rigid_iff_unitChannel
#check WeakRigidity.rigid_iff_all_unitChannels
-- Proposition 5.3.14 · p. 116. If sewing on the reconstructed Hom
-- blocks is contraction by a single e : ⨁ᵢ Vᵢ* ⊗ Vᵢ → 𝟙, its restrictions give
-- evaluations making the semisimple weakly ribbon category rigid.
-- Restricting the single morphism to a simple channel gives the pairing e below.
-- Composition sewing applied to two identities gives the double-cup identity.
-- Weak corepresentability then gives both snakes, and finite biproducts give all duals.
#check WeakRigidity.contractsCup_of_composition
#check WeakRigidity.exactPairingOfContractsCup
#check rigidOfCompositionSewing

/-! ## 5.4. Modular functors in genus zero and tensor categories -/

-- Theorem 5.4.1 (Moore–Seiberg) · pp. 116–118. Statement only. A semisimple weakly
-- ribbon category gives a unique nondegenerate genus-zero MF with standard sphere
-- blocks Hom(𝟙,W₁⊗⋯⊗Wₙ), sewing kernel ⨁ᵢ Vᵢ* ⊠ Vᵢ and moves z,b,F acting as Z,σ,G.
-- Boundary twists act by θ. In the rigid case duality gives the pairing with weights
-- dᵢ⁻¹. Conversely these prescriptions recover a unique weakly ribbon structure from
-- a nondegenerate genus-zero MF. For a cut surface, sum over labelings of cuts and
-- tensor the block for each complementary sphere, as in (5.4.4).
#check CoherentFamily.coverEquivalence
#check blockWithDualAtInfinity
-- On represented blocks the separating sewing isomorphism composes through each simple.
#check Semisimple.compositionSewEquiv
-- Example 5.4.2 · pp. 118–119. On the four-holed sphere F identifies
-- ⨁ᵢ ⟨A,B,Vᵢ⟩ ⊗ ⟨Vᵢ*,C,D⟩ with ⟨A,B,C,D⟩; Z then gives ⟨D,A,B,C⟩.
-- Taking dimensions gives the sum of products of the two three-point multiplicities.
#check sewing_finrank

/-! ## 5.5. Modular categories and modular functors for zero central charge -/

-- Theorem 5.5.1 · pp. 119–123. Statement only. For an MTC with p⁺ = p⁻, the
-- genus-zero MF extends uniquely to all genera. The once-holed torus S acts on
-- Hom(A*,H) by 3.1.17. Conversely a nondegenerate extended MF on a semisimple
-- abelian C whose reconstructed monoidal structure is rigid makes C modular with
-- p⁺ = p⁻ and finitely many simple classes.
-- Vacuum torus and dimensions of the proposed higher-genus blocks.
#check FusionCenter.exists_ribbonProjectiveRepresentation_over
#check surfaceBlock_verlinde
#check RibbonStructure.IsModular
-- With p⁺=p⁻, the actual unmarked torus block carries a linear action with unmodified twists.
#check vacuumTorus_zeroCharge
-- Lemma 5.5.2 · pp. 120–123. Statement only. Write S ∈ Aut(H) as blocks
-- Sⱼᵢ : Vᵢ⊗Vᵢ* → Vⱼ⊗Vⱼ*. The twice-holed torus relation MF9 is equivalent to the
-- ribbon morphism equality (5.5.4) for every triple of simple labels i,j,k.
-- Proposition 5.5.3 · p. 123. Statement only. For a nondegenerate C-extended MF on
-- semisimple abelian C, S₀₀ ≠ 0 implies rigidity, hence modularity.
-- Given the unit specialization of (5.5.7) on the two identity blocks,
-- divide the vacuum row by S₀₀. This recovers the contraction of 5.3.14.
-- Deriving that specialization from MF9 remains open.
theorem rigid_of_vacuum_row {C : Type*} [Category* C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
    [Linear ℂ C] [MonoidalLinear ℂ C] (W : WeakRigidity C)
    (ss : ∀ Y : C, IsFiniteSemisimple Y) (a : ℂ) (ha : a ≠ 0)
    (row : ∀ X : C, Simple X → ∃ p : W.dual.functor.obj (.op X) ⊗ X ⟶ 𝟙_ C,
      let c := weakCoevaluation (W.represents X)
      W.contractBlocks X p c c = a • c) :
    Nonempty (RigidCategory C) := by
  refine ⟨rigidOfSimpleCupContractions W ss fun X hX => ?_⟩
  obtain ⟨p, hp⟩ := row X hX
  let c := weakCoevaluation (W.represents X)
  refine ⟨a⁻¹ • p, ?_⟩
  change W.contractBlocks X (a⁻¹ • p) c c = c
  calc
    _ = a⁻¹ • W.contractBlocks X p c c := by
      simp [WeakRigidity.contractBlocks, monoidalComp,
        MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp, Linear.comp_smul]
    _ = c := by rw [show W.contractBlocks X p c c = a • c from hp, inv_smul_smul₀ ha]
#check rigid_of_vacuum_row
-- Corollary 5.5.4 · p. 123. Statement only for the action. With p⁺ = p⁻, Γ′g,n
-- acts on Hom(𝟙,H^⊗g ⊗ W₁ ⊗ ⋯ ⊗ Wₙ). For g=n=1 it is the action of 3.1.17.
#check surfaceBlock
#check handleObject
#check surfaceBlock_verlinde
#check FusionCenter.exists_ribbonProjectiveRepresentation_over
-- For the unmarked genus-one space the action is explicitly linear on Hom(𝟙,H).
#check vacuumTorusCoordinates
#check vacuumTorus_zeroCharge
-- A disk acting on a packet of boundary labels acts by the colored
-- braid action. Reassociation has trivial braid, and braids on the
-- two subdisks act independently.
#check Frobenius.Disk.associate_action
#check Frobenius.Disk.front_action
#check Frobenius.Disk.back_action
-- Remark 5.5.5 · p. 123. For arbitrary multiplicative central charge the action is
-- projective. For the unmarked torus CatLib constructs the homomorphism to PGL on
-- simple labels, sending T to the inverse twist in its matrix convention.
#check CatLib.FusionCenter.exists_ribbonProjectiveRepresentation_over

/-! ## 5.6. Towers of groupoids -/

-- Definition 5.6.1 · pp. 124–125. A tower is a symmetric monoidal groupoid T over
-- the groupoid of finite sets and bijections. Gluing removes two distinct unordered
-- boundary labels; it is functorial, commutes on disjoint pairs and respects disjoint union.
-- Example 5.6.2 · p. 125. Finite sets (delete a pair) and Teich (sew two boundaries)
-- are towers. The equality below checks symmetry of gluing at the level of finite sets.
example {I : Type*} [DecidableEq I] (boundary : Finset I) (a b : I) :
    (boundary.erase a).erase b = (boundary.erase b).erase a := by
  ext i
  simp [and_left_comm]
-- Remark 5.6.3 · p. 125. In a partial tower, either order of compatible operations
-- must be defined when the other is. At genus zero glue only distinct components.
-- Remark 5.6.4 · p. 125. The Lego moves and relations present the entire Teich tower.
-- Definition 5.6.5 · p. 126. Equivalently give fibers T_S, relabeling functors for
-- bijections, ∅ in T_∅, disjoint-union functors to T_(S⊔S′), and equivariant sewing
-- functors to T_(S∖{a,b}), with the same compatibility and associativity.
-- Proposition 5.6.6 · p. 126. Statement only. This fiber description and 5.6.1
-- are equivalent, by labeling the total group's boundary sets and reassembling its fibers.
-- On objects the total set is recovered by taking the disjoint union of fibers.
#check Equiv.sigmaFiberEquiv
-- Reassembly by the Grothendieck construction also recovers the arrows, and
-- relabeling in a groupoid gives a groupoid total space. Tower operations remain.
#check labeledFiberEquivalence
#check groupoidOfLabeledFibers
-- Definition 5.6.7 · p. 126. A tower functor preserves the boundary functor, disjoint
-- unions and gluing by coherent isomorphisms equivariant under relabeling.
-- Example 5.6.9 · p. 126. Taking the boundary of an object is a tower functor to Sets.
-- Proposition 5.6.10 · p. 127. Statement only. A tower is a symmetric tensor category
-- fibered in groupoids over Sets♯: its maps X → Y specify an embedding Y ↪ X and a
-- partition of the unused elements of X into pairs to glue.
-- Example 5.6.11 · p. 127. Fun(C) has polylinear functors C^⊠S → Vec_f as labeled
-- objects. Isomorphisms include boundary relabelings, products tensor the functors,
-- and sewing substitutes the two entries of the symmetric kernel R.
-- Definition 5.6.12 · p. 127. A representation of T in C is a tower functor T → Fun(C).
-- Theorem 5.6.13 · p. 127. Statement only. Extended modular functors correspond
-- to Teich representations whose sphere value is the identity on Vec_f.
-- Definition 5.6.14 · p. 128. A marking graph is a finite forest with internal
-- vertices carrying linearly ordered incident edges and external vertices of valence
-- one. No edge joins two external vertices.
-- Remark 5.6.15 · p. 128. Trivalent marking trees give the diagrams used for fusion paths.
-- Example 5.6.16 · p. 128. MS is the partial tower of marking graphs. Arrows consist
-- of a graph isomorphism followed by a homotopy class of move paths; gluing joins
-- external vertices of distinct components and suppresses the resulting bivalent vertex.
-- Theorem 5.6.17 · pp. 128–129. Statement only. On a semisimple abelian category,
-- MS data correspond to nondegenerate MS representations taking the isolated vertex to id.
-- Example 5.6.18 · p. 129. PTeich decorates each surface with a parameterization.
-- An arrow is a homeomorphism followed by a path of markings up to homotopy;
-- sewing promotes the identified circle to a cut.
-- Theorem 5.6.19 · p. 130. Statement only. Forgetting parameterizations is an
-- equivalence of towers, also in genus zero. Sending a genus-zero parameterization
-- to its marking graph gives PTeich₀ ≃ MS. Path uniqueness is used for full faithfulness.
#check simply_connected_iff_unique_homotopic
-- Lemma 5.6.20 · p. 130. Statement only. An extended surface homeomorphism
-- fixing its parameterization's marking graph pointwise is isotopic to identity.

/-! ## 5.7. Central extensions of modular functors -/

-- p. 130. Λ_V is the real Lagrangian Grassmannian; T_V is its fundamental groupoid.
-- At V = 0 the authors *define* the sole automorphism group to be ℤ, even though
-- the Grassmannian itself is a point.
#check FundamentalGroupoid
-- Lemma 5.7.1 · pp. 130–131. Statement only. Direct sum maps Λ_V × Λ_W to Λ_(V⊕W).
-- For isotropic N ⊂ V, N⊥/N is symplectic. Inverse image under N⊥ → N⊥/N lifts
-- Lagrangians and induces an equivalence of the specified groupoids T.
-- For the direct-sum form the orthogonal of S × T is S⊥ × T⊥, hence the
-- sum of two Lagrangians is again Lagrangian.
#check orthogonal_product
-- Restricting to N⊥ and passing to the quotient kills exactly N. The induced
-- form is alternating and nondegenerate; the groupoid equivalence remains open here.
#check exists_symplectic_reduction
-- Taking orthogonal complements commutes with the lift. Hence every
-- reduced Lagrangian gives a Lagrangian containing N.
#check orthogonal_reduction_lift
#check lagrangian_reduction_lift
-- Corollary 5.7.2 · p. 131. Statement only. For positive genus π₁(Λ_V,L) ≅ ℤ;
-- a positive generator rotates one basis line through a half-turn in a symplectic
-- plane and fixes the other basis lines. Use the separate convention above at genus zero.
-- Remark 5.7.3 · p. 131. Each path-class set between two Lagrangians is a ℤ-torsor.
-- After choosing origins, the Maslov index of a triple is the coordinate of a
-- composite minus the sum of the two component coordinates.
-- Lemma 5.7.4 · p. 131. Statement only. For H(Σ) = H₁(capped Σ;ℝ) the direct-sum
-- map gives disjoint union on Lagrangians. Sewing different components preserves H.
-- Sewing two ends of one component creates a cycle a with old H ≅ a⊥/ℝa and gives
-- an equivalence of the specified path groupoids.
#check orthogonal_product
-- Definition 5.7.6 · p. 132. Extended Teich has pairs (Σ,L ∈ ΛΣ); an arrow consists
-- of f and a path class from f_*L to L′. At each surface its automorphisms form
-- a central extension of Γ(Σ) by ℤ, canonically split for genus zero.
#check GroupExtension
-- Example 5.7.7 · pp. 132–133. Statement only. On the one-holed torus Λ ≅ ℝP¹.
-- The lifted group has generators s,t,c,γ with s²=γ⁻¹c, (st)³=s² and c,γ central.
-- For the closed torus impose c²=1 as well.
-- In particular, the cubic relation forces the square to commute with t.
#check square_commutes_of_torus_relation
-- In the closed-torus presentation, squaring s² = γ⁻¹c gives s⁴ = γ⁻².
#check torus_lift_fourth
-- In the one-holed presentation the central boundary generator is uniquely γs².
#check torusLift_eliminate_boundary
-- The underlying one-holed presentation admits lifts respecting its single cubic relation.
#check torusCubic_centralExtension_splits
-- Remark 5.7.8 · p. 133. Statement only. The one-holed torus extension splits; the
-- closed torus extension splits over ℚ but not ℤ. In genus > 1 the closed surface
-- extension remains nonsplit over ℚ.
-- Given the closed-torus presentation, its integral splitting is impossible.
-- A new lift changes the exponent −2 of its fourth power by a multiple of 4.
#check no_splitting_of_torus_fourth_power
-- In fact every rational central extension of SL₂(ℤ) splits. Lift S
-- and ST, then correct the fourth and third powers inside the kernel.
-- The cubic presentation also splits for every central kernel. The high-genus obstruction remains.
#check torusCubic_centralExtension_splits
#check rational_torus_splits
-- Definition 5.7.9 · p. 133. A charge-κ MF is a representation of extended Teich
-- with sphere space k, in which the positive central generator acts as κ times identity.
-- Choosing arbitrary lifts therefore yields the projective composition law on Γ(Σ).
#check liftedProduct_centralCharge
-- Definition 5.7.10 · pp. 133–134. Explicitly attach spaces to labeled (Σ,L),
-- maps to extended arrows, and sew via G and the induced map on Lagrangians.
-- The ordinary MF axioms are supplemented by the same central-scalar condition.
-- Theorem 5.7.11 · p. 134. Statement only. Every MTC yields an MF with κ=p⁺/p⁻.
-- Conversely a charge-κ MF induces a weakly ribbon category, modular with that
-- ratio when rigid (with the chapter's nondegeneracy convention). In the lifted
-- Lego presentation γ is central (MF10) and the square relation in MF8 gains γ⁻¹.
#check modularGaussSum
#check CatLib.FusionCenter.positive_mul_negativeGaussSum
-- Squaring the normalized surgery anomaly gives exactly p⁺/p⁻ for either rank choice.
#check surgeryAnomaly_square
-- The WZW matrices also satisfy the cubic projective relation at every
-- type and level, using the inverse twist in the positive Fourier convention.
#check WZW.DynkinType.modularRelation
#check WZW.DynkinType.anomaly_norm
#check liftedProduct_centralCharge

/-! ## 5.8. From 2D MF to 3D TQFT -/

-- pp. 135–136. An extended 3D TQFT supplies the 2D sewing map by the bordism
-- connecting the two capped marks with a ribbon. Sum over dual pairs of simple labels.
-- Theorem 5.8.1 (Reidemeister–Singer) · pp. 136–137. Statement only. Any closed
-- connected oriented 3-manifold has a Heegaard splitting. Isotopy, pre- and
-- postcomposition by maps extending over the two handlebodies, and stabilization
-- (adding one handle and gluing by s) identify exactly the homeomorphic manifolds.
-- Theorem 5.8.2 (Crane) · pp. 137–138. Statement only. Sewing vacuum labels on a
-- cut system gives a handlebody vector independent of the cuts and invariant under
-- boundary maps that extend over the handlebody.
-- For a fixed cut system, meridian twists on any subset of handles fix this vector.
#check handleVacuum_meridian
#check handlebodyState_handlewise
-- (5.8.1) · p. 138. The vacuum pairing of a genus-g splitting is multiplied by
-- D^(g−1). The checked scalar identity proves invariance under the normalization
-- change on stabilization given the torus-vacuum pairing s₀₀ = D⁻¹.
-- The recursively constructed vacuum vector and its unit component are checked.
#check handlebodyState
#check handleVacuum_π_unit
#check stabilization_scalar
-- Proposition 5.8.3 · pp. 138–139. Statement only. For the MF of Theorem 5.5.1 the
-- unextended 3D TQFT constructed by Heegaard splitting agrees with §4.4 on
-- forgetting markings. The authors describe the converse construction with full
-- C-markings as incomplete in this edition.

end Chapter05
end books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors
