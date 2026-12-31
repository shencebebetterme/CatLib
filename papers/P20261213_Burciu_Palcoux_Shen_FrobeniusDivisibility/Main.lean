/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Divisibility

/-! # Frobenius divisibility for fusion categories and their module categories

[Burciu, Palcoux and Shen, v4](https://hexagonmath.org/2612.01644v4) · [Proof guide](README.md)
· [Earlier reductions](V2.md) · [Companion paper](../P20261216_Burciu_Palcoux_SmallIndices/README.md)
· [Configuration spaces and the companion argument](Arithmetic.md)

The [arithmetic proof](WeightedProof.md) of Theorem 1.1 uses the two
inputs of `theorem11_of_ordered_weights`. The [separate GLN build](../../integrations/gln/README.md)
proves them and exports `CatLib.Frobenius.Gln.theorem11` and its consequences.
The alternative reduction `theorem11_full_of_references` states the four
geometric hypotheses of the paper explicitly.
References [6], [13], [14] in v4 correspond to [7], [15], [16] in v2.
The namespace `Palcoux` and earlier theorem names are retained for compatibility.
-/

public section
namespace CatLib.Frobenius.Palcoux

open CategoryTheory FusionCenter

/-! ## Theorem 1.1 and the reduction in §1.3 -/

/-- Equation (1.1) in the standard universes. The reduction to these
universes is `divisibility_of_standard`. -/
def Theorem11 : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C], Divisibility C

/-- The three inputs supplied in the GLN build. In the second and third
inputs one only needs arithmetic actions on the tripod and on ordered
configurations. They give simultaneous periods and boundary detection
on the coefficient systems used in Proposition 4.1. -/
theorem theorem11_of_weighted_actions (eg : Sphere.ConfigurationIntegrality)
    (tripod : Growth.WeightedPentagons) (ordered : Growth.OrderedWeights) : Theorem11 :=
  fun C _ _ => Growth.divisibility eg tripod ordered C

/-- The one-strand instance of the ordered action already supplies the
tripod test. Configuration integrality and the ordered weights suffice. -/
theorem theorem11_of_ordered_weights (eg : Sphere.ConfigurationIntegrality)
    (ordered : Growth.OrderedWeights) : Theorem11 :=
  theorem11_of_weighted_actions eg ordered.pentagons ordered

#print axioms theorem11_of_weighted_actions
#print axioms theorem11_of_ordered_weights
#check Growth.Association.detection
#check Growth.Association.five
#check Growth.pure_braids
#check Growth.uniform_lattices

/-- The entire quantified proposition, using [6], [13], [14] in
the coordinates specified by the four input propositions. -/
theorem theorem11_standard_of_references (eg : External.EsnaultGroechenig)
    (pure : External.PureBraids) (sec : External.OrderedForms)
    (inj : External.OrderedBoundary) : Theorem11 :=
  fun C _ _ => divisibility_of_references eg pure sec inj C

#print axioms theorem11_standard_of_references

open External in
/-- The arithmetic input bounds traces of powers at finitely many primes,
with a multiplier for each prime and word. It tests positive interval words with
connected support of lengths 3 through d² in rank d ≥ 4 on at least four active strands,
excluding pairs covered by the rank-one perturbation argument. All intervals
in one word touch one of two adjacent cuts. At least one twist in the word
must fail to be a rank-one perturbation of a scalar root of unity. When
the first motion acts irreducibly only cuts 0 and 1 are needed. Otherwise
the first two pairs of cuts can be omitted. Reflection cuts with only
reflection neighbors on one side are excluded. At least two proper
chords must be exceptional, and at least three if all exceptional
chords are short. This includes the four-strand case. Only representations
with no finite orbit of lines require testing. Rank three is proved for every
coloring and strand count, even with quasi-unipotent twists.
In prime rank or rank at most five, only irreducible pure restrictions remain.
In prime rank the number of strands is at most 2d, and on four strands
no proper interval twist is scalar.
The chamber input is confined to the standard five-point sphere.
It tests edge semisimplicity and primitive equations on simple summands.
Pure braid splitting provides all required edge restrictions on larger spheres.
Independent boundary tests in rank d require s ≥ 6 active marks,
with 3s + (s mod 2) ≤ d+11 and quadraticRank s ≤ d. The fixed space
of every short twist has dimension at least quadraticRank s − ⌊(s−1)/2⌋.
Every short twist on three consecutive
marks and the twist from the first to the penultimate mark have
fixed-space codimension at least (s−2)/2.
Consequently ordered forms suffice through coefficient rank six.
On six marks a pair of packet rotations excludes equality in the nested cut bound.
On any four consecutive marks each crossing short twist must move
the fixed space of the other.
For any subset T, the joint fixed space has dimension at least
s − |T| − 1. Every diagonal twist fixes at least 2s − 8 dimensions.
All products of two distinct twist differences at the same mark
must have a common kernel of dimension at least 2s − 7.
For s ≥ 7, the product of the short twist differences on the first and last
triples of five consecutive marks is zero or has rank at least two below
the larger factor rank.
Both inputs
start at level three. Boundary detection reduces the splitting input
to three strands in modular centers of twist level at least five.
Both the braided base and its center lie outside the group-theoretical
and nilpotent classes. In the weakly integral case only integral
categories are needed. On each reducible four-label block of dimension d,
test the trace pairing on positive words shorter than d² in the two
adjacent pair twists. Projectively commuting pairs and spherical
triangle groups are already handled. -/
theorem theorem11_standard_of_remaining
    (eg : Sphere.PeriodicLocalBounds)
    (three : RemainingCenterBraids) (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) : Theorem11 :=
  let five := pentagons_of_tests sec
  let boundary := boundary_of_pentagons (fun r hr => five r (by omega)) inj
  fun C _ _ => divisibility_of_proposition41
    (proposition41_of_pentagons (Sphere.configuration_iff_local.mpr eg)
      ((pureBraids_iff_remaining_centers boundary).mpr three).modular
      five boundary) C

#print axioms theorem11_standard_of_remaining

open External in
/-- A finite-field route to Theorem 1.1. In the arithmetic step the
specialization and weighted trace formulas are explicit hypotheses.
Finiteness of the rigid character set and the comparison of the
geometric characters are proved in CatLib. -/
theorem theorem11_standard_of_companions
    (arithmetic : Sphere.PeriodicCompanions)
    (three : RemainingCenterBraids) (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) : Theorem11 :=
  theorem11_standard_of_remaining (Sphere.periodicLocalBounds_of_companions arithmetic)
    three sec inj

#print axioms theorem11_standard_of_companions

open External in
/-- The arithmetic input is reduced to prime-to-characteristic
comparison on finite covers, curve tests, congruences near the
identity and the two highest weights on the special fiber. -/
theorem theorem11_standard_of_finite_fields
    (arithmetic : Sphere.PeriodicFiniteFields)
    (three : RemainingCenterBraids) (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) : Theorem11 :=
  theorem11_standard_of_companions (Sphere.companions_of_finite_fields arithmetic)
    three sec inj

#print axioms theorem11_standard_of_finite_fields

/-- Theorem 1.1 is equivalent to the central power estimates.
The reverse implication uses central induction and tensor powers.
The forward implication uses joint faithfulness and a monic annihilator. -/
theorem theorem11_iff_central_bounds : Theorem11 ↔ AllCentralBounds := by
  constructor
  · intro h C _ _ _ p hs
    exact (centralBounds_iff p).mpr ((divisibility_iff_spherical p hs).mp (h C))
  · intro h C _ _
    exact divisibility_of_central_bounds h C

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (X : C) [Simple X] (u : X ≅ (doubleDual C).obj X)

/-- The conditional conclusion in the original universes of the category. -/
theorem theorem11_of_central_bounds (h : AllCentralBounds) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  divisibility_of_central_bounds h C s X u

/-- For each spherical category and pivot the required tests concern
only one object and the finite support of the simple dimensions. -/
theorem theorem11_of_exceptional_traces
    (h : ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E] [Fintype (SimpleClass E)]
      (r : PivotalStructure E), r.IsSpherical → ExceptionalTraceEstimates r) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  divisibility_of_exceptional_traces h C s X u

/-- Source norms and compatible word presentations over extensions of the
exceptional places suffice for scalar lifting, the partial trace estimate
and the power bounds. -/
theorem theorem11_of_local_constructions (h : LocalConstructions) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  divisibility_of_local_constructions h C s X u

/-- The recoupling presentation, braided ribbon, modularity and dimension
comparison are constructed from the spherical center. This criterion assumes
high characters, braid expansion and compatible lifts on that model. -/
theorem theorem11_of_center_inputs (h : AllCenterInputs) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  divisibility_of_center_inputs h C s X u

/-- The source, word norm, mate bounds and simultaneous lifts in the
matrix product are constructed. This criterion fixes compatible target
presentations for that source. -/
theorem theorem11_of_target_presentations (h : RecoupledCenter.AllInputs) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  RecoupledCenter.divisibility h C s X u

/-- A separate presentation can be used for every positive power.
The row estimate, marked target norm and diagonal bounds follow
from the structural lifts in the matrix products and the braid inputs. -/
theorem theorem11_of_marked_lifts (h : RecoupledCenter.AllMarkedInputs) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  RecoupledCenter.marked_divisibility h C s X u

/-- The diagonal wires, including all the joins, are constructed from
the graded lattice. This criterion assumes half-braidings and duality
lifts for the fixed exterior presentations. -/
theorem theorem11_of_structural_inputs (h : RecoupledCenter.AllStructuralInputs) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  RecoupledCenter.structural_divisibility h C s X u

/-- The two braid statements on the graded models imply all local lifts
and the power bounds. -/
theorem theorem11_of_braid_inputs (h : RecoupledCenter.AllBraidInputs) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  RecoupledCenter.braid_divisibility h C s X u

/-- The intermediate reduction through directed tangles. Directed
closure is discharged in the next theorem. -/
theorem theorem11_of_directed_inputs (h : RecoupledCenter.AllDirectedInputs) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  RecoupledCenter.directed_divisibility h C s X u

/-- It suffices to control the high-degree unit characters on the
graded models of spherical centers. Directed closure is proved in Lean. -/
theorem theorem11_of_center_characters (h : RecoupledCenter.CenterCharacters) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  RecoupledCenter.character_divisibility h C s X u

theorem theorem11_of_modular_spectrum (h : RecoupledCenter.ModularSpectrum) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  theorem11_of_center_characters s X u (RecoupledCenter.characters_of_modular h)

/-- The general implication from the simple-color assertion of §4. -/
theorem theorem11_of_proposition41 (h : Proposition41) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  divisibility_of_proposition41 h C s X u

/-- Only pure braids on unit-source words of sufficiently large
content in every simple color are needed. -/
theorem theorem11_of_highPure (h : HighPure) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  theorem11_of_proposition41 s X u (highPure_iff.mp h)

/-- It also suffices to have integrality on the endomorphism blocks
of (4.1). Finite determinant image follows from the balancing law. -/
theorem theorem11_of_adjoint
    (h : ∀ (D : Type 1) [Category.{0} D] [FusionCategory ℂ D] [BraidedCategory D]
      [Fintype (SimpleClass D)] (r : RibbonStructure D), r.IsModular ℂ →
        ColoredBraid.HighAdjoint (SimpleClass.rep (C := D))) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  theorem11_of_highPure s X u fun D _ _ _ _ r hr =>
    ColoredBraid.pure_of_adjoint _ r (h D r hr)

/-- The trace condition may be tested on precisely the diagonal
labels of the disk algebra of §§2–4. -/
theorem theorem11_of_diagonal_characters (h : DiagonalCharacters) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  theorem11_of_proposition41 s X u (diagonalCharacters_iff.mp h)

/-- A geometric and arithmetic criterion for §4 using
the ordered dual diagonal system and the configuration-space case
of integrality for rigid local systems. -/
theorem theorem11_of_geometry (eg : Sphere.ConfigurationIntegrality) (h : OrderedGeometry) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  theorem11_of_central_bounds s X u (central_bounds_of_geometry eg h)

/-- Only the homogeneous chains of the given content need to be tested
in the ordered period argument. -/
theorem theorem11_of_matching (eg : Sphere.ConfigurationIntegrality) (h : PeriodMatching) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  theorem11_of_central_bounds s X u (central_bounds_of_matching eg h)

/-- The period identities can be imposed in the finite category. -/
theorem theorem11_of_finite_disks (eg : Sphere.ConfigurationIntegrality)
    (h : FiniteDiskGeometry) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  theorem11_of_central_bounds s X u (central_bounds_of_finite_disks eg h)

/-- One four-point attachment per ordered partition suffices. -/
theorem theorem11_of_attachments (eg : Sphere.ConfigurationIntegrality)
    (h : AttachmentGeometry) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  theorem11_of_central_bounds s X u (central_bounds_of_attachments eg h)

/-- It suffices to choose the two explicit pair loops on each four-point
slice and verify the chamber relations for the resulting table. -/
theorem theorem11_of_paths (eg : Sphere.ConfigurationIntegrality)
    (h : DiskPaths) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  theorem11_of_central_bounds s X u (central_bounds_of_paths eg h)

/-- Test the explicit disk homomorphisms, with no auxiliary clutching data. -/
theorem theorem11_of_disks (eg : Sphere.ConfigurationIntegrality)
    (h : DiskRigidity) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  theorem11_of_central_bounds s X u (central_bounds_of_disks eg h)

/-- Use the interval subgroups and their explicit boundary products. -/
theorem theorem11_of_cuts (eg : Sphere.ConfigurationIntegrality)
    (h : CutRigidity) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  theorem11_of_central_bounds s X u (central_bounds_of_cuts eg h)

/-- The two cohomological inputs are separate from semisimplicity of
ordinary pure braid actions on simple multiplicity spaces. -/
theorem theorem11_of_pure_geometry (eg : Sphere.ConfigurationIntegrality)
    (ss : PureSemisimplicity) (det : BoundaryDetection) (per : CoherentPeriods) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  theorem11_of_central_bounds s X u (central_bounds_of_pure_geometry eg ss det per)

/-- It suffices to have semisimplicity on ordinary one-color powers
in the original modular category, before taking the diagonal product. -/
theorem theorem11_of_braid_geometry (eg : Sphere.ConfigurationIntegrality)
    (ss : BraidSemisimplicity) (det : BoundaryDetection) (per : CoherentPeriods) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  theorem11_of_central_bounds s X u (central_bounds_of_braid_geometry eg ss det per)

/-- The period test in this reduction uses five cuts of the colored word. -/
theorem theorem11_of_five_cuts (eg : Sphere.ConfigurationIntegrality)
    (ss : BraidSemisimplicity) (det : BoundaryDetection) (per : FiveCutPeriods) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  theorem11_of_central_bounds s X u (central_bounds_of_five_cuts eg ss det per)

/-- The braided case does not require a pivotal structure or a local estimate. -/
theorem theorem11_braided [BraidedCategory C] :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  divisibility_of_braided C s X u

/-- The pointed case applies also to noncommutative groups of invertible objects. -/
theorem theorem11_pointed (pt : IsPointedTensorCategory (C := C)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  divisibility_of_pointed pt s X u

#check Divisibility.root
#check Divisibility.pivotal
#check Divisibility.fpDim
#check divisibility_iff_spherical
#check integral_four_mul_of_cover
#check isIntegral_of_integral_natCast_mul_pow
#check divisibility_of_spherical

/-! ## §§2–4. Coinvariants, braid characters and spectra

The proof of Proposition 3.1 uses local lifting of cycles.
Example 3.2 explains why the degree bound is coordinatewise.
Proposition 4.1 uses the four reference inputs listed below.
-/

#check BraidCoinvariants.existsUnique_iff
#check BraidCoinvariants.π_append
#check BraidCoinvariants.append_append_braiding
#check BraidCoinvariants.epi_mul
#check BraidCoinvariants.mul_assoc
#check BraidCoinvariants.braiding_mul
#check BraidCoinvariants.twist_obj
#check BraidCoinvariants.InvariantAlgebra
#check BraidCoinvariants.ColumnModule
#check BraidCoinvariants.unitProjection_idempotent
#check FreeColumn.SplitFamily.products
#check FreeColumn.free_products_crossing
#check PermutationSpan.dimension_bound
#check FreeColumn.card_le_of_mono
#check ColumnStages.card_le
#check GradedColumn.card_le_of_trunc
#check BraidCoinvariants.infinite_obstruction
#check GradedColumn.exists_tailShift
#check GradedColumn.exists_periodic_algebra
#check invariant_of_simple_ideal
#check invariant_of_epic_mul
#check GradedColumn.exists_zero_of_no_invariants
#check BraidCoinvariants.positiveQuotient_invariants
#check BraidCoinvariants.quotientMul_braiding
#check BraidCoinvariants.quotientMul_assoc
#check BraidCoinvariants.finite_columns
#check BraidCoinvariants.finiteType_invariants
#check BraidCoinvariants.eventually_zero_positiveQuotient
#check BraidCoinvariants.exists_generating_degree
#check BraidCoinvariants.finiteType_invariants_complex
#check BraidCoinvariants.finite_columns_complex
#check ColoredBraid.decomposition
#check ColoredBraid.wordQuotient_existsUnique_iff
#check ColoredBraid.epi_gradedMul
#check ColoredBraid.gradedMul_assoc
#check ColoredBraid.braiding_gradedMul
#check IndTensor.hexagon_reverse_product
#check indSimpleHomEquiv
#check ind_projective
#check ind_injective
#check BraidCoinvariants.IndAlgebra.pair_productMap
#check BraidCoinvariants.IndAlgebra.columnsEquiv
#check BraidCoinvariants.IndAlgebra.columnsEquiv_product
#check BraidCoinvariants.IndAlgebra.columnsEquiv_smul
#check BraidCoinvariants.noetherian_invariants
#check BraidCoinvariants.jacobson_invariants
#check BraidCoinvariants.residueEquiv
#check BraidCoinvariants.exists_fiber
#check BraidCoinvariants.fiberModel
#check BraidCoinvariants.FiberModel.connected
#check BraidCoinvariants.FiberModel.twist
#check ColoredBraid.fullIdeal
#check ColoredBraid.survives
#check exists_etale_quotient
#check FullFiber.isIso_and_lagrangian_of_colors
#check FiberIdeal.proj_action
#check FiberIdeal.local_module
#check FullFiber.iso_of_lagrangian_quotient
#check FullFiber.lagrangian
#check FiberPairing.perfect
#check FiberPairing.central_finrank
#check FiberPairing.cup_mul
#check MultiplicityPairing.perfect
#check LocalPairing.bijective_and_perfect
#check BraidCoinvariants.pairingAt_perfect_of_etale
#check FullFiber.localized_simple
#check FullFiber.reverseProductTwist_colors
#check FullFiber.modular_lagrangian
#check FullFiber.modular_localized_simple
#check FullFiber.modular_localized
#check FullFiber.modular_free
#check RingExtension.isIso_of_reduce
#check RingExtension.separable_of_etale
#check BraidCoinvariants.BaseColumns.evalHom_product
#check BraidCoinvariants.BaseColumns.isMonHom_generator
#check FullFiber.lemma24
#check FullFiber.relativeBar
#check ColoredBraid.high_degree_mem_range
#check FullFiber.modular_high_degree
#check BraidCoinvariants.exists_power_smul_mem_columns_of_fiber
#check IndTensor.exists_pair
#check IndTensor.rotation_pair
#check IndTensor.rotation_twice
#check IndTensor.rotation_tensor
#check Hochschild.traceFunctor
#check Hochschild.traceFunctor_free
#check Hochschild.traceFunctor_free_map
#check Hochschild.freeBimodAdjunction
#check Hochschild.bimod_exact_iff
#check Hochschild.coinvariant_free_projective
#check Hochschild.coinvariant_resolutions
#check Hochschild.Rotation.trace_balance
#check Hochschild.Rotation.traceFreeIso
#check Hochschild.Invariant.trace_eq
#check BraidCoinvariants.IndAlgebra.outer_tmul
#check BraidCoinvariants.IndAlgebra.noetherian_enveloping
#check BraidCoinvariants.IndAlgebra.regular_finiteBimod
#check BraidCoinvariants.IndAlgebra.finite_kernel
#check BraidCoinvariants.IndAlgebra.finite_presentation
#check BraidCoinvariants.IndAlgebra.exists_wrap
#check BraidCoinvariants.IndAlgebra.free_finite
#check BraidCoinvariants.IndAlgebra.finite_resolution
#check BraidCoinvariants.IndAlgebra.regular_resolution
#check Hochschild.indTrace_rightExact
#check Hochschild.coinvariant_trace_free
#check Hochschild.derivedTraceIso
#check Hochschild.derivedTraceZero
#check Hochschild.Bar.d_succ
#check Hochschild.Bar.signed_contraction
#check Hochschild.Bar.freeIso
#check Hochschild.Bar.resolution
#check Hochschild.Bar.contractible_iff_separable
#check Hochschild.Bar.Contractible.boundary
#check Hochschild.homology_lift_split
#check Hochschild.homology_lift_iso
#check Hochschild.Bar.trace_last
#check Hochschild.Bar.trace_d
#check Hochschild.Bar.boundary_comp
#check Hochschild.Bar.comparison
#check Hochschild.indHomologyIso
#check Hochschild.coinvariant_homology
#check BraidCoinvariants.IndAlgebra.trace_free_finite
#check Hochschild.finite_derived
#check BraidCoinvariants.IndAlgebra.derivedTrace_finite
#check Hochschild.Bar.coefficient_apply
#check Hochschild.Bar.mapThree_scalar
#check Hochschild.Bar.mapChains_scalar
#check ColoredBraid.Dilation.scale_mul
#check ColoredBraid.Dilation.spans_homology_all
#check BraidCoinvariants.IndAlgebra.homology_smul
#check BraidCoinvariants.IndAlgebra.homology_finite
#check BraidCoinvariants.IndAlgebra.comparison_cokernel_finite
#check BraidCoinvariants.IndAlgebra.comparison_power_of_fiber
#check ColoredBraid.Dilation.homologyGrading
#check ColoredBraid.Dilation.high_degree_image
#check Hochschild.Bar.lifts_iff
#check ColoredBraid.Dilation.localLifting_iff
#check ColoredBraid.Dilation.high_comparison
#check ColoredBraid.Dilation.high_period_endpoints
#check Hochschild.extend_comparison
#check Hochschild.clear_segment
#check Hochschild.clear_derived
#check BraidCoinvariants.IndAlgebra.localExactFor_of_points
#check Hochschild.Bar.local_factor
#check Hochschild.Bar.local_factor_image
#check BraidCoinvariants.IndAlgebra.local_insertion_image
#check BraidCoinvariants.IndAlgebra.localLifting_of_insertion
#check Hochschild.compareTwo_injective
#check Hochschild.selected_induction
#check Hochschild.Bar.inserts_ordinary
#check BraidCoinvariants.IndAlgebra.exactAtPoints_cokernel
#check BraidCoinvariants.IndAlgebra.localLifting_of_middle
#check Hochschild.Bar.front_contraction
#check Hochschild.Bar.lift_middle_cycle
#check BraidCoinvariants.BaseColumns.simple_sections
#check BraidCoinvariants.IndAlgebra.middleExact_of_free
#check BraidCoinvariants.IndAlgebra.localLifting_of_free_split
#check Hochschild.Bar.project_balance
#check BraidCoinvariants.IndAlgebra.splitAt_of_separable
#check BraidCoinvariants.IndAlgebra.localLifting_of_lemma24
#check FullFiber.simple_lemma24
#check ColoredBraid.Dilation.localLifting_of_colors
#check ColoredBraid.Dilation.high_comparison_of_colors
#check ColoredBraid.Dilation.period_endpoints_of_colors
#check exists_small_braided
#check FullFiber.diagonal_localLifting
#check FullFiber.diagonal_comparison
#check FullFiber.exists_diagonal_comparison

/-! ### §3. Example 3.2 and the failure of a total-degree cutoff -/

#check TotalDegree.charge_data
#check TotalDegree.example3_2
#check TotalDegree.unbounded

/-! ### §§4.4–4.5. Vanishing and integral braid representations -/

#check TwistQuotient.interval_class_zero
#check Hochschild.atZero_fixed
#check Hochschild.atOne_fixed
#check FullFiber.product_slides
#check indTwist_slide
#check ColoredBraid.Dilation.high_intervals
#check FullFiber.diagonal_intervals
#check Hochschild.Bar.boundary_three
#check Hochschild.Bar.boundary_four
#check Hochschild.Bar.compareWindow
#check Hochschild.Bar.mapThree
#check Hochschild.Bar.classThree_in_range_iff
#check Hochschild.Bar.period_endpoints
#check Ordered.invariantEquiv
#check Ordered.boundaryOne_chainOne
#check Ordered.boundaryOne_compareOne
#check Ordered.localizedH₀
#check Ordered.localized_compareZero_surjective
#check FullFiber.localChains
#check FullFiber.localChainsThree
#check ColoredBraid.ContentGrading.high_degree_zero
#check ColoredBraid.high_degree_mem_column_subquotient
#check Hochschild.boundaryOne_comp_boundaryTwo
#check Hochschild.boundaryTwo_comp_boundaryThree
#check Hochschild.boundaryThree_comp_boundaryFour
#check Hochschild.compareHomologyThree
#check Hochschild.period_factors_supported
#check Hochschild.period_endpoints
#check Hochschild.exists_power_smul_mem_range
#check Hochschild.high_degree_of_localization
#check Hochschild.period_factors_of_localization
#check TwistQuotient.summand
#check TwistQuotient.vanishing
#check BraidPadding.exists_embedding
#check highUnitBraidSpectrum_iff
#check highUnitBraidCharacters_iff
#check isIntegral_eigenvalue_of_integral_traces
#check monochromaticBraidSpectrum_iff_characters
#check braid_eigenvalue_isUnit
#check braid_closure_isIntegral
#check ColoredBraid.eigenvalue_isUnit
#check exists_projective_integral_form
#check ColoredBraid.exists_integral_form

/-! ## §§5–8. Norm estimates and the inverse trace tensor

`DiagonalObject.contractive_of_presentation` uses the actual product pivot,
representing object and central action. The scalar lifts follow from
`WordCoordinates.scalarLifts_of_frame`. In §5, scalar extension and duality
normalization are in §5.1, norm conventions in §5.2, contractions in §5.3,
finite collections of lattices in §5.4 and simultaneous norms in §5.5.
-/

#check exists_absoluteValue_of_finitePlace
#check nonarchimedean_of_finitePlace
#check exists_pow_between_of_finitePlace
#check inverseTrace_tree
#check inverseTrace_meridian
#check center_inverseTrace_meridian
#check MeridianExpansion.integral_edge
#check MeridianExpansion.resolved
#check CyclicContraction.eigenvalue_isIntegral
#check CyclicContraction.product_isIntegral
#check Polarization.multinomial_bound
#check Polarization.of_log_loss
#check Polarization.polar_diagonal
#check Polarization.invariant
#check Polarization.integral_invariant
#check PlacePermutation.pivot
#check PlacePermutation.alternating_zero
#check PlacePermutation.span_good
#check PlacePermutation.integral_span
#check PlacePermutation.integral_evaluation
#check FiniteBicommutant.mem_span
#check PlacePermutation.orbit_functional
#check PlacePermutation.gl_dense
#check PlacePermutation.schur_weyl
#check PlacePermutation.integral_commutant
#check PlacePermutation.unbalanced_zero
#check PlacePermutation.coefficients_intertwine
#check PlacePermutation.integral_mixed
#check PlacePermutation.multilinear_test
#check PlacePermutation.of_contractions
#check Fischer.adjoint
#check Cayley.inner_omega
#check Cayley.row_power
#check Cayley.term_insert
#check Cayley.cayley
#check Cayley.inner_D_pow
#check Cayley.average_D
#check Cayley.average_right
#check Cayley.average_bound
#check Reynolds.avg_translate
#check Reynolds.integrate_bound
#check Reynolds.orbit_constant
#check Reynolds.act_lifts
#check Reynolds.mixed_orbit_constant
#check Reynolds.orbit_constants
#check Reynolds.valued_specialization
#check Reynolds.specialize_act
#check Reynolds.unit_ball
#check Reynolds.integral_basis_extension
#check ValuedDescent.closed
#check ValuedDescent.Realizable.embed
#check ValuedDescent.of_embed
#check ValuedDescent.incomparable
#check ValuedDescent.simultaneous
#check ValuedDescent.valued_conjugate
#check ValuedDescent.Realizable.algebraic
#check ValuedDescent.threshold
#check ValuedDescent.realize_cut
#check ValuedDescent.sphere
#check ValuedDescent.polynomial_comparisons
#check ValuedDescent.rational
#check ValuedDescent.realize_closed
#check ValuedDescent.extend_valuation
#check ValuedDescent.realize
#check Reynolds.map_act
#check Reynolds.lift_group
#check Reynolds.descend_basis
#check Reynolds.finite_group_field
#check Reynolds.integral_basis_finite
#check Reynolds.integral_basis_in
#check ValuedDescent.closed_residue
#check UltraLimit.closed
#check UltraLimit.size_eq_zero
#check UltraLimit.nonarchimedean
#check UltraLimit.abs_incl
#check UltraLimit.tendsto_residue
#check UltraLimit.spherical
#check UltraLimit.surjective
#check UltraLimit.limit_cardinal
#check UltraLimit.complex_equiv
#check UltraLimit.complex_spherical
#check residue_prime_of_finitePlace
#check exists_spherical_of_finitePlace
#check ValuedDescent.coefficient_section
#check inverseNorm_gauge
#check bounded_rigidForm
#check fusion_specialization
#check valuation_specialization
#check UltraLimit.limit_gauge
#check algebraic_of_finite_fibers
#check common_point_of_finite_fibers
#check GaugeData.joint_eval
#check GaugeData.same_orbit
#check GaugeData.finiteChoices_map
#check GaugeData.valuation_reduction
#check UltraLimit.limit_joint
#check BraidCoordinates.coord_tensorator
#check BraidCoordinates.entries_change
#check BraidCoordinates.pull
#check BraidCoordinates.finite
#check UltraLimit.limit_braid
#check LineScales.recoupling
#check LineScales.braid_map
#check Vacuum.transform
#check Vacuum.correction
#check UltraLimit.Specializes.unit_limit
#check UltraLimit.limit_vacuum
#check UltraLimit.limit_structural
#check UltraLimit.MatrixLimit.invertible
#check UltraLimit.BasisLimit.integral
#check LocalTensor.transfer
#check LocalTensor.complex_return
#check LocalTensor.pad_block
#check LocalTensor.integral_of_packed
#check LocalTensor.stages
#check LocalTensor.simultaneous
#check TreeFrame.reconstruct
#check TreeFrame.trace_dual
#check TreeFrame.bounded_comparison
#check TreeFrame.join
#check FusionTree.frame
#check FusionTree.bounded_units
#check TreeFrame.projection_le
#check FusionTree.vertex_row
#check FusionTree.compare
#check FusionTree.compare_lattices
#check FusionTree.compare_normalized
#check FusionTree.coord_bound
#check TreeFrame.row_transport
#check BraidCoordinates.slot_repr
#check BraidCoordinates.gauge_slot
#check BraidCoordinates.moving_frame
#check BraidCoordinates.braid_coeff
#check BraidCoordinates.braid_bound
#check BraidCoordinates.vacuum_bound
#check BraidCoordinates.left_orthogonal
#check BraidCoordinates.right_orthogonal
#check BraidCoordinates.left_forward
#check BraidCoordinates.right_backward
#check BraidCoordinates.forward_coeff
#check BraidCoordinates.backward_coeff
#check BraidCoordinates.forward_bound
#check BraidCoordinates.backward_bound
#check BraidCoordinates.limit_frames
#check BraidCoordinates.gauge_realize
#check BraidCoordinates.realize_limit
#check BraidCoordinates.Structural.specialize
#check BraidCoordinates.specialize_family
#check BraidCoordinates.simultaneous_frames
#check inversePairing_independent
#check TreeFrame.inverse_entry
#check BraidCoordinates.unit_tree
#check BraidCoordinates.coord_tree
#check BraidCoordinates.carry_tensor
#check BraidCoordinates.WordExpression.of_coordinates
#check BraidCoordinates.WordExpression.vacuum_col
#check BraidCoordinates.WordExpression.vacuum_row
#check BraidCoordinates.WordExpression.braid_words
#check BraidCoordinates.WordExpression.assoc_words
#check BraidCoordinates.WordExpression.assoc_inv_words
#check BraidCoordinates.WordExpression.left_unit
#check BraidCoordinates.WordExpression.right_unit
#check BraidCoordinates.comp_entry
#check BraidCoordinates.tensor_entry
#check BraidCoordinates.trace_entry
#check BraidCoordinates.inverse_expression
#check TensorAxes.block
#check FusionTree.change_tensor_repr
#check FusionTree.change_bilinear
#check PackedBlock.integral
#check FusionTree.stage_ops
#check FusionTree.stage_trace
#check FusionTree.word_lattice
#check FusionTree.WordLattice.iso_isometry
#check BraidCoordinates.operation_entries
#check BraidCoordinates.structural_arrows
#check BraidCoordinates.word_frame_bounds
#check BraidCoordinates.simultaneous_words
#check BraidCoordinates.word_lattice_at_place
#check BraidCoordinates.exists_word_lattice
#check Contraction.sum_edge
#check Contraction.corner_join
#check Contraction.Diagram.chain
#check Contraction.last_loop
#check Contraction.Scaled.join
#check Contraction.Scaled.internal
#check Contraction.Scaled.final
#check Contraction.Own.merge
#check Contraction.eliminate_sum
#check Contraction.eliminate_scaled
#check Contraction.graph_le
#check Contraction.incident_card
#check Contraction.pair_wire
#check Contraction.pair_le
#check Contraction.contractions_of_closed
#check LocalTensor.contraction_bounds
#check BraidCoordinates.word_lattice_of_diagrams
#check Contraction.Bundle.Same.tensor
#check Contraction.Bundle.Built.split
#check Contraction.Bundle.Built.split_left
#check Contraction.glue_sum
#check Contraction.closeRight_test
#check Contraction.loop_sum
#check Contraction.Expansion.bound
#check Contraction.Expansion.trace
#check Contraction.Expansion.meridian
#check Contraction.Bundle.resolved_rect
#check Contraction.Realizes.join
#check Contraction.Realizes.loop
#check Contraction.Diagram.realizes
#check Contraction.closed_of_links
#check Contraction.Ports.atVertex
#check Contraction.Ports.two
#check Contraction.diagram_bounds
#check Contraction.OnPorts.constant
#check Contraction.OnPorts.bilinear
#check Contraction.OnPorts.pairing
#check Contraction.OnPorts.twoOutput
#check Contraction.composeHom_bent
#check Contraction.traceHom_bent
#check Contraction.Expansion.dualTensor
#check Contraction.tensorHom_model
#check Contraction.inverseCup_test
#check Contraction.Expansion.inverseCup
#check Contraction.Mark.resolved
#check Contraction.Mark.composition
#check Contraction.Mark.parallel
#check Contraction.Mark.trace
#check Contraction.Mark.inverse
#check Contraction.operations_on_ports
#check Contraction.word_diagrams
#check Contraction.Mark.crossing
#check BraidCoordinates.fixed_moves
#check BraidCoordinates.word_lattice_of_links
#check Contraction.colored_closure_isIntegral
#check Contraction.framing_mem
#check Contraction.braidValues_integral
#check Contraction.integral_links_of_characters
#check BraidCoordinates.word_lattice_of_characters
#check FusionTree.SumFrame.entry_assemble
#check FusionTree.SumFrame.norm_le_iff
#check FusionTree.SumFrame.comp
#check FusionTree.SumFrame.trace
#check FusionTree.SumFrame.tensor_le
#check FusionTree.SumFrame.single
#check FusionTree.SumFrame.test
#check FusionTree.SumFrame.orth
#check FusionTree.Presentations.eval_tensor
#check FusionTree.Presentations.hasFrame
#check FusionTree.Presentations.trace
#check FusionTree.Presentations.orth
#check FusionTree.Presentations.sourceNorm
#check FusionTree.Presentations.size_lift
#check FusionTree.Presentations.size_join
#check FusionTree.Presentations.supports
#check BraidCoordinates.source_norm_of_characters
#check FusionTree.SumFrame.pull_frames
#check FusionTree.SumFrame.frames_of_dimensions
#check DiagonalObject.cleared_of_word_lattice
#check DiagonalObject.DiagonalWords.trace
#check DiagonalObject.DiagonalWords.contractive
#check DiagonalObject.HasTransfer.contractive
#check DiagonalObject.exceptional_of_lattices
#check BraidCoordinates.exceptional_of_characters
#check trace_pullback
#check dimension_pullback
#check nondegenerate_pullback
#check modular_pullback
#check RecoupledCenter.modular
#check RecoupledCenter.dimension
#check exceptional_of_center_inputs
#check divisibility_of_center_inputs
#check FusionTree.WordLattice.dual_coordinate
#check FusionTree.Box.comp_le
#check FusionTree.Box.tensor_le
#check FusionTree.Box.trace_le
#check FusionTree.Box.test
#check FusionTree.Exterior.word_lattice
#check FusionTree.Exterior.covers
#check FusionTree.Exterior.supports
#check FusionTree.Exterior.sums_le
#check ExteriorFunctor.compare_monoidal
#check ExteriorFunctor.lift_le
#check CentralLift.natural
#check CentralLift.pair_lift
#check FusionTree.Paired.map
#check FusionTree.SumFrame.dualImage_le
#check FusionTree.Partner.tensor_cup
#check FusionTree.Partner.tensor_eval
#check BraidCoordinates.SmallPartner.mates
#check BraidCoordinates.Pairings.scalars
#check BraidCoordinates.Pairings.mates
#check CentralLift.lift_unit_pair
#check CentralLift.rows
#check CentralLift.source
#check CentralLift.matrixSource
#check RecoupledCenter.factor_ne
#check RecoupledCenter.factor_le
#check RecoupledCenter.source
#check IntegralPresentation.prod
#check IntegralPresentation.close
#check PairSource.accepts
#check PairSource.cleared
#check PairSource.contractive
#check RecoupledCenter.exceptional
#check RecoupledCenter.divisibility
#check WordNormBounds.shifts_of_word_sums
#check WordNormBounds.DirectSumBounds.hasWordSums
#check IntegralPresentation.wordSums
#check FusionTree.SumFrame.flatten
#check FusionTree.Presentations.hasSums
#check TargetTags.recover
#check TargetTags.tensor_mem
#check TargetTags.dual_mem
#check TargetTags.eval_tensor
#check TargetTags.trace
#check TargetTags.covers
#check TargetTags.retract
#check TargetTags.crossing
#check TargetTags.eval_μ
#check DiagonalObject.MarkedPowers.iterate
#check DiagonalObject.MarkedPowers.expansion
#check DiagonalObject.MarkedPowers.trace
#check DiagonalObject.MarkedWires.close
#check DiagonalObject.MarkedWires.ratio
#check DiagonalObject.MarkedWires.contractive
#check DiagonalObject.MarkedWires.powers_le
#check IntegralPresentation.coordinates
#check DiagonalObject.MarkedWires.local_bound
#check SourceMark.source_tensor
#check SourceMark.prod_lifts
#check SourceMark.Coherent.assoc_hom
#check SourceMark.Coherent.right_inv
#check SourceMark.Cups.pair
#check SourceMark.presentation
#check SourceMark.covers
#check SourceMark.liftable
#check SourceMark.caps
#check FusionTree.SumFrame.projection_le
#check FusionTree.SumFrame.frame_at
#check CentralLift.hasSums
#check CentralLift.mate_pair
#check CentralLift.marked_rows
#check SourceMark.Wiring.local_bound
#check CentralLift.rows_wiring
#check CentralLift.local_bound
#check CentralLift.fitted_bound
#check RecoupledCenter.marked_ratio
#check RecoupledCenter.marked_spherical
#check RecoupledCenter.marked_divisibility
#check FusionTree.SumFrame.by_columns
#check FusionTree.SumFrame.assoc_hom
#check FusionTree.SumFrame.assoc_inv
#check FusionTree.SumFrame.left_hom
#check FusionTree.SumFrame.right_inv
#check FusionTree.present_left
#check FusionTree.present_right
#check FusionTree.Presentations.coherent
#check FusionTree.Exterior.associators
#check FusionTree.Exterior.unitors
#check BraidCoordinates.prepared
#check BraidCoordinates.coherent
#check FusionTree.SumFrame.cup_le
#check FusionTree.SumFrame.eval_le
#check BraidCoordinates.dualBounds
#check FusionTree.SumFrame.mapped_tensor
#check FusionTree.SumFrame.mapped_cup
#check FusionTree.SumFrame.mapped_eval
#check FusionTree.SumFrame.mapped_dual_join
#check FusionTree.Exterior.sums_tensor
#check FusionTree.Exterior.sums_split
#check ExteriorFunctor.change_tensor
#check CentralLift.tensorMap_image
#check CentralLift.neutralMap_image
#check CentralLift.good_tensor
#check CentralLift.good_join
#check CentralLift.steps
#check CentralLift.good_split
#check CentralLift.good_entrance
#check CentralLift.good_exit
#check CentralLift.fitted
#check FusionTree.SumFrame.cross_hom
#check FusionTree.SumFrame.cross_inv
#check FusionTree.SumFrame.twist_word
#check FusionTree.SumFrame.twist_sum
#check FusionTree.SumFrame.mapped_drinfeld
#check BraidCoordinates.crossings
#check BraidCoordinates.twist_leaf
#check BraidCoordinates.twist
#check RecoupledCenter.pivot
#check RecoupledCenter.marked_targets
#check RecoupledCenter.structural_divisibility
#check SourceMark.test_left
#check BlockFrame.half
#check SourceMark.central_of_blocks
#check FusionTree.Presentations.unitSums
#check CentralLift.covers
#check MatrixCrossing.pure
#check ExteriorFunctor.transfer
#check CentralLift.swap_good
#check CentralLift.central
#check CentralLift.structural
#check BraidCoordinates.two_sided
#check SourceMark.realize_sum
#check SourceMark.dual_maps
#check SourceMark.duality_of_blocks
#check SourceMark.dual_of_pairing
#check BraidCoordinates.twist_inv
#check PivotalTransport.turn_compatible
#check PivotalTransport.turn_product
#check FusionTree.SumFrame.two_sided
#check ExteriorFunctor.transfer_cup
#check ExteriorFunctor.transfer_cap
#check CentralLift.pure_cup_le
#check CentralLift.pure_cap_le
#check CentralLift.pure_cup
#check CentralLift.pure_cap
#check CentralLift.dual_pair
#check CentralLift.duality
#check RecoupledCenter.structural_targets
#check RecoupledCenter.braid_spherical
#check RecoupledCenter.braid_bounded
#check RecoupledCenter.all_central_bounds
#check RecoupledCenter.braid_divisibility
#check Orientation.transpose_twice
#check Orientation.compatible_self
#check Orientation.Compatible.both
#check BraidCoordinates.Pairings.normalized
#check Alexander.Place.finite
#check Alexander.Carries.tensor
#check Alexander.Tracked.assoc
#check Alexander.Tracked.braid
#check Alexander.twist_torsion
#check Alexander.exists_color
#check Alexander.Carries.cycle_power
#check Alexander.Framed.framing
#check Alexander.Framed.eigenvalue
#check Alexander.Framed.integral
#check Alexander.close_trace
#check Alexander.Traced.comp
#check Alexander.Traced.tensor
#check Alexander.Traced.integral
#check Alexander.Signs.Witness.closed
#check Alexander.Signs.Witness.cup
#check Alexander.Signs.Witness.cap
#check Alexander.route
#check Alexander.orient_closed
#check BraidCoordinates.Pairings.left_labels
#check BraidCoordinates.Pairings.admits
#check Alexander.integral_links
#check RecoupledCenter.marked_spherical_of_links
#check RecoupledCenter.directed_spherical
#check RecoupledCenter.directed_bounds
#check RecoupledCenter.directed_divisibility
#check Alexander.Family.Maps.comp
#check Alexander.Family.empty
#check Alexander.Operator.Good.scale
#check Alexander.Operator.Good.tensor
#check Alexander.Operator.assoc
#check Alexander.Operator.Good.empty
#check Alexander.output_good
#check Alexander.Operator.positive_braid
#check Alexander.Operator.negative
#check Alexander.switch
#check Alexander.Family.first
#check Alexander.Operator.cap_good
#check Alexander.Operator.cup_good
#check Alexander.Operator.positive_negative
#check Alexander.Operator.pivotal_cap_good
#check Alexander.Operator.Both.dual
#check Alexander.Operator.Generated.both
#check Alexander.Operator.Generated.realize
#check Alexander.Operator.Generated.framing
#check Alexander.Operator.Generated.unframe
#check Alexander.Operator.Pair.compatible
#check Alexander.valid_move
#check Alexander.valid_change
#check Alexander.valid
#check Alexander.directed_closure
#check Alexander.links_of_characters
#check RecoupledCenter.of_characters
#check RecoupledCenter.character_bounded
#check RecoupledCenter.character_bounds
#check RecoupledCenter.character_divisibility
#check RecoupledCenter.characters_of_modular

/-! ### §4 revisited. Proposition 4.1 and its geometric inputs -/

#check ColoredBraid.simple_iff
#check ColoredBraid.SupportedSpectrum.extend
#check ColoredBraid.SupportedSpectrum.raise
#check ColoredBraid.SupportedSpectrum.detect
#check ColoredBraid.foldColors_split
#check ColoredBraid.supported_of_word
#check ColoredBraid.high_pure_iff
#check Palcoux.proposition41_iff
#check Palcoux.highPure_iff
#check Palcoux.central_bounds_of_highPure
#check ArtinBraid.pure_eq
#check ArtinBraid.scalar_exponent
#check Alexander.twist_level
#check ColoredBraid.double_period
#check ColoredBraid.colored_period
#check ColoredBraid.determinant_period
#check ColoredBraid.finite_determinant
#check ColoredBraid.finite_determinant_subspace
#check integral_of_paired_traces
#check integral_of_conjugation
#check ColoredBraid.adjoint_iff
#check ColoredBraid.block_induction
#check DualBlock.assoc
#check DualBlock.compatible
#check DualBlock.endEquiv_action
#check DiskMap.disk_square
#check DiskMap.columns_action
#check FullFiber.diskEnd_action
#check FullFiber.diskEnd_trace
#check adjointDual_action
#check FullFiber.dualDisk_action
#check FullFiber.diagonal_spectrum_iff
#check Palcoux.diagonalCharacters_iff
#check Palcoux.central_bounds_of_diagonalCharacters
#check Boundary.finite_restriction
#check Boundary.product_slices
#check Boundary.ordered
#check Boundary.colored
#check Boundary.along_of_interval
#check Boundary.class_zero
#check ColoredBraid.Dilation.rigidity_of_intervals
#check FullFiber.diagonal_rigidity
#check BraidPadding.full_pure
#check BraidPadding.around_action
#check BraidPadding.full_balance
#check BraidPadding.DiskTwist.period
#check BraidPadding.colored_twist_period
#check BraidPadding.colored_outer
#check Sphere.ordered_range
#check Sphere.ordered_three
#check Sphere.diagonal_period
#check Sphere.diagonal_outer
#check Sphere.dual_action
#check Sphere.high_vanishing
#check Sphere.parabolic_of_vanishing
#check Constituent.split
#check Constituent.irreducible_of_atom
#check Constituent.eigenvalue_on_atom
#check Constituent.StableSpan.integral
#check Parabolic.retract
#check Parabolic.constituent
#check Sphere.ConfigurationIntegrality
#check Sphere.integral_of_parabolic
#check Sphere.block_rigid
#check Sphere.block_integral
#check Sphere.high_characters
#check Constituent.fixedLift_of_semisimple
#check Constituent.FixedLift.transport
#check Constituent.FixedLift.finite_cover
#check Constituent.semisimple_of_adjoint
#check Sphere.semisimple_of_ordered
#check Sphere.colored_semisimple
#check Sphere.characters_of_geometry
#check Palcoux.OrderedGeometry
#check Palcoux.proposition41_of_geometry
#check Palcoux.central_bounds_of_geometry
#check Sphere.Four.generate
#check Sphere.Four.pair_period
#check Boundary.primitive_eq
#check Boundary.primitive_annihilates
#check Sphere.Four.gap_criterion
#check Sphere.Four.interval_embedding
#check Constituent.project_commutant
#check Sphere.Four.normalization
#check Sphere.Four.Normalization.period_criterion
#check Sphere.Four.Normalization.period_natural
#check Sphere.Four.Normalization.constant
#check Sphere.Four.Normalization.endpoints
#check Sphere.Four.Normalization.centralizer
#check Disk.single
#check Disk.System.tensor
#check Disk.System.descend_covector
#check Disk.System.descent
#check Disk.System.constant_column
#check Boundary.factor_semisimple
#check Boundary.Detects.slice_semisimple
#check Sphere.Four.Normalization.primitives
#check Sphere.Four.coordinates
#check ColoredBraid.Dilation.project_natural
#check ColoredBraid.Dilation.project_stable
#check ColoredBraid.Dilation.scale_separate
#check ColoredBraid.Dilation.LocalPeriod.extend
#check ColoredBraid.Dilation.Chart.coordinates
#check ColoredBraid.Dilation.hasPeriods_of_matching
#check Sphere.ordered_of_matching
#check Palcoux.orderedGeometry_of_matching
#check Palcoux.central_bounds_of_matching
#check Disk.twist_middle
#check Disk.twist_first
#check Disk.slot_factor
#check Disk.slot_scale
#check Disk.fourChains_degree
#check Disk.fourChains_factor
#check Disk.fourPieces_degree
#check Disk.chart
#check Disk.match_pieces
#check Disk.Assembly.pairing
#check Disk.assembly
#check Disk.joint_parts
#check Disk.represent
#check Disk.points_span
#check Disk.Assembly.covector
#check Disk.testFour
#check Disk.testFive
#check Disk.assembleFour
#check Disk.inclusion_scale
#check Disk.test_separate
#check Disk.product_face
#check Disk.right_face
#check Disk.cyclic_face
#check Disk.boundary_five
#check Disk.pentagon_iff
#check Disk.localPeriod
#check Disk.matching
#check Sphere.matching_of_finite
#check Palcoux.matching_of_finite_disks
#check Palcoux.central_bounds_of_finite_disks
#check Sphere.Four.quotient_zero
#check Disk.middle_fixed
#check Disk.first_fixed
#check Disk.Attachment.value_eq
#check Disk.Attachment.separate
#check Boundary.Coordinates.changePath
#check Disk.Table.choices
#check Disk.Table.onDisks
#check Disk.Table.separate
#check Disk.Table.periods
#check Sphere.ordered_of_tables
#check Palcoux.central_bounds_of_attachments
#check Disk.empty_slot
#check Disk.change4
#check Disk.cancel0
#check Disk.cancel1
#check Disk.cancel2
#check Disk.cancel3
#check Disk.cut
#check Disk.pentagon_of_positive
#check Disk.cyclic_of_positive
#check Disk.Table.coherent_of_chambers
#check Disk.disk_order
#check Disk.coordinates
#check Disk.model_action
#check Disk.match_front
#check Disk.match_back
#check Disk.front_action
#check Disk.back_action
#check Disk.coordinates_action
#check Disk.realizes_four
#check Disk.internal_of_disjoint
#check Disk.layouts
#check Disk.full_block
#check Disk.suffix_action
#check Disk.zero_action
#check Disk.one_action
#check Disk.around_commutes
#check Disk.full_central
#check Disk.zero_inside
#check Disk.one_inside
#check Disk.Endpoints.disjoint
#check Disk.endpoint_zero
#check Disk.endpoint_one
#check Disk.attachment
#check Disk.active_order
#check Disk.fromPaths
#check Sphere.diagonalTable
#check Sphere.table_of_paths
#check Palcoux.central_bounds_of_paths
#check Sphere.Four.Triangle.disk_power
#check Sphere.Four.Triangle.kill
#check Sphere.Four.hom_of_triangle
#check Sphere.projection_period
#check Sphere.Four.third_period
#check Sphere.Four.triangle_iff
#check Disk.cycle_power
#check Disk.back_twist
#check Disk.zero_twist
#check Disk.one_twist
#check Disk.zero_period
#check Disk.one_period
#check Disk.unique_slice_iff
#check Disk.Intervals.slide
#check Disk.Intervals.nested
#check Disk.Intervals.residual_slide
#check Disk.Intervals.overlap
#check Disk.interval_twist
#check Disk.pair_product
#check Disk.TwistProduct.period
#check Disk.product_period
#check Disk.unique_slice
#check Disk.slice_endpoints
#check Disk.Order.compare
#check Disk.reorder
#check Disk.slice_conjugate
#check Disk.standard_conjugate
#check Disk.allSlices_iff
#check Boundary.add_frame
#check Boundary.adjust_pair_iff
#check Sphere.Four.Frames.lift
#check Sphere.Four.Frames.trivial_iff
#check Disk.turns_central
#check Disk.spin_frames
#check Disk.framed_iff
#check Disk.all_frames_iff
#check Boundary.finite_semisimple
#check Boundary.graph_semisimple
#check Sphere.Four.Frames.semisimple_iff
#check Boundary.conjugate_semisimple
#check Disk.TreeComparison.detects
#check Disk.TreeComparison.semisimple
#check Disk.standardDisks
#check Disk.normalizations
#check Disk.restrict_trivial
#check Sphere.high_of_disks
#check Palcoux.proposition41_of_disks
#check Palcoux.central_bounds_of_disks
#check Disk.Intervals.right_exchange
#check Disk.Intervals.left_exchange
#check Disk.pure_intervals
#check Disk.pure_away
#check Disk.Cuts.root
#check Disk.Cuts.root_vanishing
#check Disk.Cuts.separated
#check Disk.Cuts.boundary_trivial
#check Disk.Cuts.four
#check Disk.Cuts.small
#check Disk.Cuts.shift_loop
#check Disk.Cuts.positions
#check Disk.Cuts.pairs_iff
#check Boundary.common_primitive
#check Boundary.product_lift
#check Disk.Cuts.induction_on_cuts
#check Disk.Cuts.detect
#check Sphere.Four.semisimple_of_central
#check Disk.Cuts.Semisimple.ordered
#check Disk.Cuts.Semisimple.slices
#check Sphere.disks_of_cuts
#check Palcoux.central_bounds_of_cuts
#check Disk.Layout.assoc
#check Disk.Slots.cut_assemble
#check Disk.Layout.suffix
#check Disk.Layout.Acts.front
#check Disk.Slots.turn_acts
#check Disk.Slots.act_of_offsets
#check Disk.Slots.offsets_of_turn
#check Disk.Slots.partition
#check Disk.Slots.mem_points_iff
#check Boundary.split_on_generators
#check Disk.Layout.dual_interval
#check Disk.Slots.packed_semisimple
#check Disk.Cuts.last_cut
#check Disk.Slots.all_cuts
#check Boundary.SplitFamily.subspace
#check Disk.Slots.natural_cut
#check Disk.Slots.natural_turn
#check Disk.Slots.retract
#check Disk.Slots.of_constant
#check Disk.Slots.repeated_splitting
#check Boundary.SplitFamily.of_weights
#check Disk.Slots.resolution
#check Disk.Slots.cover
#check Disk.Slots.Axis.split
#check Disk.Slots.Axis.weight
#check Disk.Slots.compare
#check Disk.Slots.compare_dual
#check Disk.Slots.of_plain
#check Boundary.of_split_on_generators
#check Disk.Slots.flat_action
#check Disk.Slots.uniform_full
#check Disk.Slots.plain_acts
#check Disk.Slots.transfer_dual
#check Disk.Slots.plain_split
#check Boundary.dual_semisimple
#check Disk.Slots.all_outputs
#check Disk.Slots.repeated_of_pure
#check Disk.Slots.cuts_of_pure
#check Sphere.semisimple_of_pure
#check Sphere.cuts_of_pure
#check Palcoux.central_bounds_of_pure_geometry
#check Boundary.normal_restriction
#check Disk.Slots.braid_iff_pure
#check Disk.Slots.unitary_braid_splitting
#check Disk.Slots.unitary_pure_splitting
#check Disk.Slots.reverse_splitting
#check Boundary.tensor_semisimple
#check DiskMap.power_square
#check Disk.Slots.by_retract
#check DiskMap.onPairs_action
#check DiskMap.pair_retract
#check DiskMap.product_splitting
#check Palcoux.pure_of_braid
#check Palcoux.central_bounds_of_braid_geometry
#check Disk.crossing_cup
#check Disk.rotate_free
#check Disk.rotate_last_free
#check Disk.twist_part
#check Disk.Spelling.out_multiply
#check Disk.Spelling.cycle_shift
#check Disk.Spelling.edge0_desc
#check Disk.Spelling.edge1_desc
#check Disk.Spelling.edge2_desc
#check Disk.Spelling.edge3_desc
#check Disk.Spelling.edge4_desc
#check Disk.Spelling.cyclic_iff
#check Disk.Spelling.pentagon_iff
#check Disk.Spelling.align_out
#check Disk.Entry.evaluate
#check Disk.raw_samples
#check Disk.word_relations_iff
#check Sphere.Four.joint
#check Sphere.Four.symmetric_joint
#check Sphere.Four.reverse_period
#check Sphere.Four.exchange_periods
#check Sphere.Four.mean_cocycle
#check Sphere.Four.FrameProjection.affine
#check Sphere.Four.framed_periods
#check Disk.reversible
-- The signed rotation in §4.3, equation (4.3).
#check Disk.cyclic_of_paths
#check Disk.cyclic_choices
#check Disk.Intervals.pass_step
#check Disk.Intervals.cross_twist
#check Disk.Intervals.complementary
#check Disk.sphere_complement
#check Disk.colored_congr
#check Disk.Motion.comp
#check Disk.pass_action
#check Disk.cross_action
#check Disk.associate_action
#check Disk.turn_action
#check Disk.Motion.transport
#check Disk.rotate_disks
#check Disk.standard_input
#check Disk.standard_paths
#check Disk.standard_cyclic
#check Disk.alternate_standard
#check Disk.align_action
#check Disk.Reads
#check Disk.FiveCuts
#check Disk.FivePeriods
#check Disk.Links.after
#check Disk.Panel.reads
#check Disk.join_action
#check Disk.Spelling.panel0
#check Disk.Spelling.panel1
#check Disk.Spelling.panel2
#check Disk.Spelling.panel3
#check Disk.Spelling.panel4
#check Disk.pentagon_of_cuts
#check Disk.relations_of_five
#check Sphere.coherent_of_five
#check Palcoux.central_bounds_of_five_cuts
#check Disk.Reads.correction
#check Disk.Reads.step
#check Disk.telescoping
#check Disk.basisTest_iff
#check Disk.Cuts.conjugate_loops
#check Disk.cutTests_iff
#check Disk.fivePeriods_iff_tests
#check Disk.readAt_unique
#check Disk.reads_iff_entry
#check Sphere.Four.normalize_range
#check Hodge.Integral.add
#check Hodge.Interval.primitives
#check Hodge.Interval.normalization
#check Hodge.Sections.exchange
#check Hodge.average_affine
#check Hodge.Pullbacks.compare
#check Hodge.Gluing.transport
#check Hodge.adapt
#check Hodge.Adapted.read
#check Hodge.Polygon.cancel
#check Hodge.five_of_canonical
-- Godfard [15, §2 and Theorem 1.1] and [16, Theorem 4.27, Remark 5.4 and Corollary 5.5(3)].
#check External.PureBraids
#check External.CanonicalSection
#check External.NormalizedBoundary
#check External.boundary_injection
#check Sphere.high_of_godfard
#check Palcoux.proposition41_of_godfard
#check Disk.Cuts.reorder_surjective
#check Disk.Cuts.chartMap_semisimple
#check Hodge.Packets.triangle
#check Hodge.Packets.endpoints
#check Sphere.Four.average_exists
#check Hodge.fourForms_nonempty
#check Sphere.finite_ordered
#check Hodge.standardChamber_finite
#check External.orderedForms_small
#check External.orderedForms_iff
#check External.OrderedForms
#check Hodge.OnEdge.restrict_value
#check Hodge.OnEdge.transport
#check Hodge.five_of_ordered
#check Disk.Cuts.orderedMoving_map
#check Disk.Cuts.ordered_split_map
#check External.orderedBoundary_small
#check External.orderedBoundary_iff
#check External.OrderedBoundary
#check External.OrderedBoundary.colored
#check Sphere.high_of_ordered
#check Palcoux.proposition41_of_ordered
#check Disk.Slots.finite_action_small
#check Disk.Slots.braid_small
#check External.ModularPureBraids
#check Constituent.Detects.fixedLift
#check Boundary.solve_of_small_tests
#check Boundary.joint_of_irreducible
#check External.boundary_small_rank
#check External.boundary_rank_le
#check External.boundary_beyond_double
#check External.OrderedFormsAt.five_active
#check External.FiveChamber.joint
#check Hodge.Packets.three_joint
#check Boundary.semisimple_of_joint
#check Hodge.Packets.chart_semisimple
#check External.AffineImage.transfer
#check Hodge.Packets.chart_atom
#check Hodge.Packets.compatible_of_five
#check External.orderedFormsAt_iff_five
#check External.pentagonTests_iff
#check External.boundary_of_pentagons
#check Hodge.edges_of_cuts
#check Hodge.five_of_pentagon
#check Sphere.high_of_pentagon
#check Palcoux.proposition41_of_pentagons
#check External.OrderedFormsAt.rank_two
#check Boundary.single_equation
#check Boundary.strict_family
#check External.Chord.crossing_motion
#check External.Chord.packet_normal
#check External.Chord.packet_detect
#check External.boundary_above_rank
#check External.OrderedFormsAt.rank_three
#check Boundary.chain_rank
#check External.Chord.packet_fixed
#check External.Chord.Extension.long
#check External.Chord.packet_chain
#check External.boundary_chain
#check Boundary.joint_of_simple_subrepresentations
#check External.Chord.relation_support
#check External.Chord.independent_omissions
#check External.Chord.fixed_bound
#check External.boundary_packet_fixed_space
#check External.Chord.packet_covector
#check External.Chord.CyclicFive.transfer
#check External.Chord.CyclicFive.one_way
#check External.Chord.WindowWitness.obstruction
#check External.Chord.largeWindow_of_failure
#check External.Chord.joint_of_thin_window
#check External.Chord.WindowWitness.expand_kernel
#check External.Chord.WindowWitness.fixed_expansion
#check External.Chord.WindowWitness.strict
#check External.boundary_endpoints
#check External.Chord.WindowWitness.kernel_codimension
#check External.Chord.WindowWitness.kernel_sum
#check External.Chord.packet_normal_next
#check External.Chord.packet_detect_next
#check External.Chord.WindowWitness.hit_next
#check External.Chord.WindowWitness.some_four
#check External.Chord.WindowWitness.triple_step
#check External.Chord.WindowWitness.triple_bound
#check External.boundary_triples
#check External.Chord.joint_of_thin_twists
#check External.OrderedFormsAt.rank_four
#check External.Chord.WindowWitness.forced_rank
#check External.Chord.WindowWitness.six_rank
#check External.boundary_below_marks
#check External.Chord.WindowWitness.face_primitive
#check External.Chord.WindowWitness.adjacent_primitive
#check External.Chord.WindowWitness.pair_growth
#check External.Chord.WindowWitness.pair_bound
#check External.boundary_pair_count
#check External.Chord.WindowWitness.grow_by_two
#check External.Chord.WindowWitness.shrink_right
#check External.Chord.WindowWitness.interval_count
#check External.boundary_intervals
#check External.Chord.WindowWitness.opposite_packet
#check External.Chord.WindowWitness.strict_interval_count
#check External.boundary_strict_intervals
#check External.rotate_moving
#check External.Chord.WindowWitness.pull_pattern
#check External.Chord.WindowWitness.six_strict
#check External.boundary_rank_six
#check External.Chord.WindowWitness.short_products
#check External.Chord.insert_packet
#check External.Chord.WindowWitness.band_vector
#check External.Chord.bands_generate
#check External.Chord.WindowWitness.outer_rank
#check External.boundary_bands
#check External.Chord.WindowWitness.front_vector
#check External.Chord.WindowWitness.front_test
#check External.Chord.WindowWitness.front_rank
#check External.Chord.WindowWitness.first_linear
#check External.Chord.WindowWitness.pair_image
#check External.Chord.WindowWitness.double_band
#check External.Chord.WindowWitness.matching
#check External.Chord.WindowWitness.strict_bands
#check External.boundary_double_bands
#check External.Chord.slide_packet
#check External.Chord.WindowWitness.inactive_any
#check External.Chord.WindowWitness.first_distinct
#check External.Chord.WindowWitness.parity_bands
#check External.boundary_parity_bands
#check External.Chord.WindowWitness.suffix_image
#check External.Chord.WindowWitness.suffix_step
#check External.Chord.WindowWitness.suffix_count
#check External.Chord.WindowWitness.short_fixed
#check External.Chord.joint_of_short_fixed
#check External.boundary_quadratic
#check External.Chord.WindowWitness.short_rank
#check External.Chord.joint_of_short_rank
#check External.Chord.WindowWitness.arc_bound
#check External.Chord.WindowWitness.two_arcs
#check External.Chord.WindowWitness.diagonal_rank
#check External.Chord.joint_of_diagonal
#check External.Chord.WindowWitness.moves_neighbors
#check External.Chord.WindowWitness.products
#check External.Chord.CyclicFive.projected_product
#check External.Chord.joint_of_thin_neighbors
#check External.Chord.WindowWitness.sparse_fans
#check External.Chord.SparseFans.mixed
#check External.Chord.SparseFans.product_rank
#check External.Chord.SparseFans.shared_kernel
#check External.Chord.joint_of_mixed
#check External.OrderedFormsAt.rank_five
#check External.OrderedFormsAt.rank_six
#check External.AffineImage.full_support
#check External.AffineImage.centralizer_trivial
#check External.Chord.detects_packets
#check External.Chord.DetectsPackets.side
#check External.Chord.DetectsPackets.neighbors
#check External.Chord.DetectsPackets.inside
#check External.Chord.neighbors_of_nontrivial
#check External.Chord.boundary_neighbors
#check External.Chord.small_joint
#check External.orderedBoundaryAt_iff_triples
#check External.orderedBoundaryAt_iff_simple
#check Disk.Cuts.fixedLift_root
#check Disk.Slots.proper_cuts
#check Sphere.pureStep_range
#check Disk.Slots.pure_of_step
#check Disk.Slots.step_of_smaller
#check Disk.Slots.pure_iff_three
#check External.modularPureBraids_iff_three
#check Disk.Slots.pure_of_finite_ordered
#check Disk.Slots.pure_small_level
#check External.modularThreeBraids_iff
#check Boundary.finite_permutation
#check Boundary.eigen_span
#check Disk.Frame.split
#check Disk.Frame.closed_frame
#check Disk.Slots.splitting_of_pointed_center
#check Disk.Slots.group_theoretical_braid_splitting
#check Disk.Slots.group_theoretical_pure_splitting
#check fpDim_mem_levelField
#check integral_of_quadratic_level
#check global_dvd_level_pow
#check group_theoretical_of_prime_power_level
#check Disk.Slots.pure_integral_prime_power
#check Boundary.of_tensor_square
#check CatLib.ClosedSimpleClasses.nilpotent_of_ambient
#check Disk.Slots.splitting_on_image
#check Disk.Slots.nilpotent_colored_step
#check Disk.Slots.nilpotent_pure_splitting
#check Disk.Slots.nilpotent_braid_splitting
#check Disk.Slots.nilpotent_of_weak_prime_power_level
#check Disk.Slots.pure_weak_prime_power
#check Disk.Slots.pure_weak_odd_prime_power
#check Disk.Slots.pure_through_four
#check External.modularThreeBraids_iff_remaining
#check Disk.Slots.splitting_on_image_arbitrary
#check Disk.Slots.pure_of_center
#check External.pureBraids_iff_modular
#check External.pureBraids_iff_centers
#check Disk.Slots.pure_of_integral_part
#check External.RemainingCenterBraids.integral
#check External.RemainingCenterBraids.weak
#check semisimple_iff_trace_separates
#check ShortSpan.full
#check ShortSpan.semisimple_iff
#check Disk.Slots.triple_words_finite
#check Disk.Slots.three_iff_traces
#check SphericalTriangle.finite_small
#check Disk.Slots.split_small_block
#check Disk.Slots.three_iff_remaining_traces
#check External.pureBraids_iff_remaining_centers
#check Palcoux.proposition41_of_modular_pure
#check Palcoux.proposition41_unitary
#check Palcoux.corollary45_unitary
#check External.Periodic.mul
#check External.periodic_product
#check External.Peripheral
#check External.Peripheral.finiteOrder
#check External.traceZero
#check External.parabolic_traceZero
#check External.restrictH1_apply
#check External.localKernel
#check External.Peripheral.rigid_traceZero
#check External.Periodic.quasiUnipotent
#check External.Periodic.traceZero
#check External.Compactification
#check External.IntegralModel
#check External.IntegralModel.stableSpan
#check External.RigidIntegrality
#check External.integralModel_rank_one
#check External.rigidIntegrality_commutative
#check External.cyclicTwists_peripheral
#check External.twistData_iff
#check ColoredBraid.configuration_classifies
#check ColoredBraid.monodromyBraids
#check CatLib.PlaneConfiguration.block_turn
#check CatLib.Frobenius.Motion.disk_iff_round
#check External.finite_twist_classes
#check External.uniform_twist_period
#check External.rigidCharacters_finite
#check External.Companion.above_prime
#check External.Companion.eventually_good
#check External.Companion.integral_of_padic
#check External.Companion.separate
#check External.Companion.PointTests.transport
#check External.Companion.Specialization
#check External.Companion.local_bound
#check Sphere.configuration_of_companions
#check External.Companion.Comparison.arithmetic
#check External.Companion.OnCovers.h1Equiv
#check External.Companion.CurveData.glue
#check External.Companion.FiberTests.of_towers
#check External.Companion.FiberTests.of_estimates
#check External.Companion.EnoughCurves.companion
#check External.Companion.FiniteFieldInput.specialization
#check External.Companion.integral_of_finite_fields
#check Sphere.configuration_of_finite_fields
#check External.esnaultGroechenig_small
#check External.esnaultGroechenig_iff
#check Disk.interval_pair
#check External.RankTwo.span_of_periodic_pairs
#check Constituent.stableSpan_of_periodic_pairs
#check External.stableSpan_rank_two
#check External.stableSpan_rank_two_quasi
#check Constituent.integral_sandwich
#check Constituent.StableSpan.integral_coordinates
#check External.integralModel_iff_stableSpan
#check External.integralModel_rank_two
#check External.rigid_iff_rank_three
#check External.esnaultGroechenig_iff_rank_three
#check Sphere.configuration_iff_rank_three
#check Constituent.translated_character_field
#check Constituent.stableSpan_iff_character
#check Constituent.integralModel_iff_character
#check Constituent.trace_of_connected
#check External.integralModel_iff_interval_traces
#check Sphere.configuration_iff_interval_traces
#check RankOneUpdate.integral
#check RankOneUpdate.integral_update
#check RankOneUpdate.trace_pair_quasi
#check External.integralModel_three_of_reflection_quasi
#check RankOneUpdate.trace_pair
#check External.integralModel_three_of_reflection
#check Sphere.configuration_iff_reduced
#check External.integralModel_rank_three_repeated
#check CatLib.Frobenius.Reflection.integral_traces
#check External.integralModel_three_distinct
#check External.integralModel_three_equal
#check External.integralModel_three_pair
#check External.integralModel_three
#check External.parabolic_iff_traceZero
#check External.integralModel_three_quasi
#check External.rigidIntegrality_three
#check External.esnaultGroechenig_iff_four
#check External.integralModel_rank_three_on_three
#check Sphere.configuration_iff_beyond_triple
#check External.algebraic_character
#check External.configuration_trace_field
#check External.TraceField.finite
#check External.TraceField.outside
#check External.TraceField.integral_of_bounded
#check WordBound.independent
#check WordBound.power_bound
#check WordBound.uniform
#check WordBound.trace_of_short
#check WordBound.trace_of_short_connected
#check RankOneUpdate.rank_one_span
#check RankOneUpdate.trace_cutoff
#check External.integralModel_four_reflections
#check External.Hexagon.auxiliary
#check RankOneUpdate.BadCycle.transverse
#check External.reflection_traces
#check External.integralModel_rank_three_reflections
#check Constituent.normal_degree
#check External.OrderedCover.integral_of_components
#check External.integralModel_of_small_components
#check External.integralModel_of_reducible
#check RankOneUpdate.regular_commute
#check RankOneUpdate.SimpleFive.first
#check External.integralModel_four_nonscalar
#check External.FourStrands.shapes
#check External.Forget.cut_disk
#check External.Forget.factor
#check External.Forget.fixed
#check External.Forget.retract
#check External.Forget.kernel_scalar
#check External.Forget.descend_rigid
#check External.Forget.ascend
#check External.integralModel_four_rank_three
#check RankOneUpdate.Chords.Diagram.not_regular
#check External.reflections_of_nonscalar
#check External.integralModel_rank_three_nonscalar
#check External.finite_image_of_finite_line
#check External.integralModel_of_finite_line
#check External.normal_prime
#check External.Motion.normal
#check External.Motion.adjacent
#check External.Motion.inactive_of_short
#check External.HexagonAction.not_regular
#check External.Motion.diameter
#check External.reflections_of_active
#check External.integralModel_rank_three_active
#check Disk.Mask.cut_disk
#check Disk.Mask.cut_index
#check Disk.Mask.retract
#check External.scalar_projective_center
#check External.Profile.shift
#check External.Profile.factor
#check External.Profile.preserved
#check External.Profile.kernel
#check External.integralModel_active_strands
#check External.integralModel_rank_three
#check External.integralModel_through_three
#check External.rigidIntegrality_through_three
#check External.quasi_finite_determinant
#check External.StrandDescent.Summand.rigid
#check External.Profile.model_of_atoms
#check External.Profile.rigid_atom
#check External.Profile.integralModel_of_active
#check External.integralModel_three_active
#check External.integralModel_four_inactive
#check External.integralModel_four_prime_scalar
#check External.Motion.simpleMotions_of_prime
#check External.Motion.short_chain
#check External.Motion.strand_bound
#check External.Motion.strand_bound_periodic
#check External.Profile.traceCase_of_failure
#check External.Profile.integralModel_of_traceCase
#check RankOneUpdate.cycle_tests
#check RankOneUpdate.PentagonWalk.both
#check External.Hexagon.pentagon_traces
#check External.integralModel_four_diagonals
#check External.integralModel_four_reflections_all
#check External.trace_of_reflection_cycles
#check External.Hexagon.interval_flip
#check External.Hexagon.interval_triples
#check External.trace_three_letters
#check Constituent.integral_of_normal
#check Constituent.stableSpan_of_normal_product
#check External.normal_of_planes
#check External.integralModel_of_motion_tests
#check External.Motion.moving_character
#check External.integralModel_of_fans
#check External.integralModel_of_motions
#check External.integralModel_reflections
#check External.trace_of_fan_reflections
#check External.integralModel_of_fan_tests
#check Constituent.fg_operators
#check Constituent.stableSpan_iff_integralCharacter
#check Constituent.stableSpan_of_product
#check RankOneUpdate.trace_insert
#check RankOneUpdate.trace_of_local_cut
#check RankOneUpdate.trace_of_short_uncut
#check External.Motion.cover_pair
#check External.integralModel_of_remote
#check External.integralModel_one_exception
#check External.moving_character_of_leaves
#check External.integralModel_adjacent_exceptions
#check External.integralModel_two_short
#check External.exceptionalSupport_of_failure
#check External.exceptional_four
#check External.testWords_finite
#check External.integralModel_iff_short
#check External.integralModel_iff_local
#check External.esnaultGroechenig_of_local
#check Sphere.configuration_iff_local
-- Esnault–Groechenig [7, Theorem 1.1 and Remark 2.4], as used in §4.4.
#check External.EsnaultGroechenig
#check External.configuration
#check Palcoux.proposition41_of_references
#check Palcoux.central_bounds_of_references
#check Palcoux.divisibility_of_references
#check Palcoux.squared_iff_positive_root
#check Palcoux.theorem11_of_references
#check Palcoux.theorem11_full_of_references
#check Palcoux.theorem11_standard_of_references
#check External.CollisionTree.commute
#check External.CollisionTree.product
#check External.disk_collision
#check External.CollisionCharts.lift
#check External.CollisionCharts.peripheral
#check External.OnConfigurationCovers
#check External.OnConfigurationCovers.colored
#check FusionCategory.intrinsicDim_eq
#check squaredNorm_eq_of_scalar
#check Palcoux.positiveNorm_spec
#check Palcoux.Intrinsic
#check Palcoux.intrinsic_iff
#check Palcoux.theorem11_intrinsic
#check Palcoux.theorem11_of_configuration_covers
#check integral_basis_at_place
#check Reynolds.integral_basis
#check CyclicContraction.product_le_one_of_finitePlace
#check basisSize.row
#check test_of_inversePairing
#check IntegralTensors.sourceNorm
#check UltrametricNormLaws.exists_orthonormal
#check UltrametricNormLaws.quotient_basis
#check BlockFrame.exists_bounded
#check SourceNorm.frames
#check SourceFrames.exists_coordinates
#check WordMoves.regroup
#check BlockNorm.ofFinite_tensor_le
#check WordFrame.coordinates
#check WordCoordinates.norm
#check WordCoordinates.norm_bent
#check WordCoordinates.norm_test
#check WordCoordinates.exists_projection_of_frame
#check WordCoordinates.exists_repeated_projection
#check ScalarLift.decompose_iff
#check WordCoordinates.Gain.contractions
#check WordCoordinates.scalarLifts_iff_no_gain
#check abv_det_le_prod
#check weighted_detValue_le
#check exists_better_refinement
#check exists_small_defect
#check contraction_loss_le
#check contraction_gain_nonpos
#check detValue_exact
#check detValue_exact_le
#check restrictedChange_defect
#check FiltrationSquare.ofSubmodules
#check detValue_subquotient_le
#check contraction_defect
#check ScalarLift.decompose_outer
#check ScalarLift.cup_parts
#check ScalarLift.aroundAdj
#check ScalarLift.middle_loss
#check WordCoordinates.column_bound
#check WordCoordinates.realize_columns
#check WordCoordinates.left_projection
#check WordCoordinates.cut_compare
#check WordCoordinates.cut_laws
#check WordCoordinates.cut_projection
#check LeftSplit.induced
#check LeftSplit.splitsSum
#check ScalarLift.middle_splits
#check CutInduced.basis
#check CutInduced.width
#check WordCoordinates.cut_pair_of_frame
#check WordCoordinates.CutPair.variation_bound
#check WordCoordinates.CutPair.weighted_loss
#check WordCoordinates.Context.quotient
#check WordCoordinates.Context.collapse_bound
#check WordCoordinates.Context.stages
#check WordCoordinates.Context.Stages.insert
#check WordCoordinates.Context.Stages.contract
#check WordCoordinates.Context.Stages.loss
#check WordCoordinates.Context.Stages.change_lower
#check BasisPair.Projects.part_eq
#check BasisPair.two
#check BasisPair.three
#check BasisPair.Projects.width
#check TensorCut.sides_nat
#check TensorCut.Split.restrict
#check TensorCut.Split.project
#check TensorCut.Fits.restrict
#check TensorCut.quotient
#check TensorCut.Fits.regroup
#check BasisPair.Restricts.defect
#check TensorCut.meet
#check TensorCut.image_quotient
#check TensorCut.splits
#check TensorCut.Family.Upper.three
#check TensorCut.Family.Upper.refine
#check TensorCut.slide_isometry
#check TensorCut.restore_killed
#check TensorCut.restore_image
#check TensorCut.restore_norm
#check TensorCut.step_loss
#check TensorCut.Family.Upper.all_middle
#check TensorCut.Family.upper_iterate
#check TensorCut.Family.Upper.nonneg
#check WordCoordinates.scalarLifts_of_frame
#check StructuralMoves.coordinates_of_presentation
#check DiagonalObject.contractive_of_presentation
#check LocalConstructions.of_presentations
#check FiltrationSquare.theta_weighted
#check FiltrationSquare.weighted_gain
#check FiltrationPath.exists_step
#check WordCoordinates.Gain.subquotient
#check subquotient_basis
#check WordCoordinates.bottom_basis
#check WordCoordinates.top_basis
#check WordCoordinates.endpointsOfOuter
#check WordCoordinates.Endpoints.loss_ge
#check WordCoordinates.HasFiltrations
#check WordCoordinates.scalarLifts_of_filtrations
#check SourceFrames.exists_coordinates_with_lifts
#check WordNormBounds.HasScalarLifts
#check WordNormBounds.partialTrace_pow_le
#check WordNormBounds.trace_le_one_of_expansion
#check actionPartialTrace_represented
#check hasContractiveDiagonal_of_expansion
#check hasContractiveDiagonal_of_coordinates
#check delignePivotal_left
#check delignePivotal_right
#check delignePivotal_spherical
#check simple_generator_cover
#check generator_word_retract
#check DiagonalObject.evaluate
#check DiagonalObject.insert_dinatural
#check DiagonalObject.dimension
#check DiagonalObject.action_diagonalTest
#check DiagonalObject.action_tensor
#check DiagonalObject.iteratedAction_eq
#check DiagonalObject.expansion
#check DiagonalObject.PairMoves.close_le
#check DiagonalObject.close_partialTrace
#check DiagonalObject.trace_le
#check DiagonalObject.contractive_of_filtrations
#check traceDual_traceDualBasis
#check deligneDiagonal_eq_sum
#check deligneTrace_iff
#check diagonal_action
#check diagonal_sq
#check deligneDiagonal_even_pow
#check ratio_le_diagonal
#check boundedDiagonal_of_local_matrices
#check isIntegral_of_bounded_diagonal
#check divisibility_of_local_traces
#check centralGenerator_summand
#check exceptionalPlaces_finite
#check ratio_le_one_off_exceptional
#check centralBounds_of_exceptional_traces
#check divisibility_of_exceptional_traces
#check HasLocalConstruction.contractive
#check LocalConstructions.centralBounds
#check divisibility_of_local_constructions

/-! ## §9.1. Proposition 9.1 and faithful gradings

Proposition 9.1 uses the dimension of the adjoint subcategory. The neutral
component of a faithful grading gives the equivalent family of bounds
in the paragraph following the proof. The braided case is unconditional.
-/

#check LocalChain.proposition91
#check LocalChain.proposition91_braided
#check LocalChain.kernelGrading_faithful
#check LocalChain.grading_index
#check LocalChain.adjoint_iff_all_gradings
#check graded_divisibility_sqrt
#check graded_divisibility_fpDim
#check graded_divisibility_sqrt_of_braided
#check graded_divisibility_fpDim_of_braided

/-! ## §9.2. Internal ends and block normalization

The internal end gives (9.1). The opposite-block comparison gives (9.2),
and the sum over the rectangular block gives (9.3).
-/

#check ModuleLink.squaredNorm_traces
#check ModuleLink.squaredNorm_positive_integral
#check Local.internalHom_fpDim
#check Local.internalEnd_fpDim
#check Local.rectangular_fpDim
#check Local.equation9_2
#check Local.diagonal_fpDim
#check LocalBlock.categorical_dimension_eq

/-! ## §9.3. Exchange of factors, (9.4)–(9.5) and Theorem 1.2

The exchange construction realizes (9.4) for all simples at once.
Pseudo-unitarity gives (9.5). Theorem 1.2 below uses the reference reduction.
`Gln.theorem12` applies the GLN proof to the same exchange construction.
-/

#check Linking.canonical
#check ModuleLink.gradedCorner
#check ModuleLink.equation9_5
#check Palcoux.theorem12_of_references
#check Palcoux.strong_of_pseudoUnitary_of_references

/-! ### Corollary 1.3. Based rings and semisimple quasi-Hopf algebras -/

#check Palcoux.corollary13_basedRing_of_references
#check Palcoux.corollary13_quasiHopf_of_references
#check Palcoux.kaplanskySixth_of_references

/-! ### Corollary 9.2. Equivalence of the two universal FP assertions -/

#check graded_fpDivisibility
#check StrongFrobenius.ordinary
#check Palcoux.corollary92

/-! ### Alternative reductions using supplied odd-product data -/

#check ModuleLink.hasGradedCorner_of_product
#check ModuleLink.module_divisibility
#check OddProduct.diagonal
#check OddTensor.squared_norm
#check ModuleLink.module_divisibility_of_oddTensor
#check ModuleLink.squaredNorm_of_corner
#check ordinary_iff_strong

/-! ## §10. Restriction to one component, Lemma 10.1 and (10.1) -/

#check Local.orbit_iff_retract
#check Local.stable_complement
#check Local.orbitIndecomposable
#check Local.projectedHom
#check Local.projected_dim
#check Local.restricted_end
#check Local.lemma10_1

/-! ## Theorem 1.4, Corollary 10.2 and (1.2)

The restricted exchange construction supplies the categorical quotient.
The FP implications assume strong Frobenius for the smaller category.
`Gln.strong_of_pseudoUnitary` discharges this assumption for a pseudo-unitary
subcategory in the separate build.
-/

#check Local.theorem1_4_of_references
#check Local.theorem1_4_fp
#check Palcoux.theorem14_pseudoUnitary_of_references
#check Palcoux.local_module_of_references
#check Palcoux.local_module_pseudoUnitary_of_references
#check Palcoux.corollary102_of_references
#check Local.corollary10_2_fp
#check Local.equation1_2_of_references
#check Local.local_fp

/-! ### Alternative reductions through restricted adjunctions and supplied corners -/

#check Local.theorem1_4_pseudoUnitary
#check LocalTrace.module_trace_orbit
#check LocalTrace.internalHomIso
#check LocalTrace.theorem1_4
#check LocalTrace.corollary10_2
#check Local.theorem1_4
#check Local.equation1_2

/-! ## Equation (10.2) and the integral case -/

#check Local.integer_quotient
#check Palcoux.integer_quotient_of_references

/-! ## §§1.1 and 11. The local subcategory and the adjoint subcategory -/

#check LocalChain.localClasses_inclusions
#check LocalChain.mem_localClasses_iff
#check LocalChain.generated_adjoint_divisibility
#check LocalChain.local_divisibility_of_dual_mem
#check LocalChain.local_divisibility_braided
#check LocalChain.local_dimension_symmetry
#check Local.fpDim_orbit
#check LocalBlock.generated_opposite_iff
#check Local.opposite_local_fpDim
#check LocalBlock.categoricalDim_orbit
#check Local.fpDim_block_sum
#check LocalBlock.categoricalDim_block_sum
#check LocalBlock.opposite_local_categoricalDim

/-! ### Proposition 11.1 and criterion (11.1) -/

#check LocalChain.chain_eq_generated
#check LocalChain.proposition111

/-! ### Example 11.2. Cyclic permutation of factors -/

#check CyclicExample.example112
#check CyclicExample.two_factors

/-! ## Additional statements in §§1–8

The historical v3 comparison is in [V3.md](V3.md).
The reference versions of Corollary 4.5 and the 1-Isaacs implication below
have counterparts `Gln.corollary45` and `Gln.one_isaacs` in the separate build. The homology comparison and the transfer of
norms are independent of them.
-/

#check one_isaacs_of_references
#check ColoredBraid.Dilation.proposition31
#check ColoredBraid.Dilation.proposition31_graded
#check TotalDegree.monomialEquiv
#check TotalDegree.monomialEquiv_mul
#check TotalDegree.invariant_basis
#check proposition42
#check ColoredBraid.exists_split_braided_form
#check corollary45_of_references
#check CentralNorm.proposition61
#check CentralNorm.proposition61_of_braided
#check CentralNorm.Estimates.dual_bounds
#check CentralNorm.Estimates.isometry
#check CentralNorm.SumWord.blocks
#check CentralNorm.lemma71
#check CentralNorm.lemma81
#check CentralLift.lemma82
#check RecoupledCenter.lemma82

/-! ### After §8.2. The earlier bounded-power criteria remain available separately. -/

#check proposition83
#check proposition83_generator

end CatLib.Frobenius.Palcoux
