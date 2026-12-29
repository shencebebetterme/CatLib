/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:39:36 +08:00
-/
import papers.P20231128_Decoppet_DualizabilityOfFusion2Categories.Main
import papers.P20241219_Decoppet_Sanford_MoritaConnectedness.Main
import papers.P20240305_Decoppet_FermionicExtensions.Main
import papers.P20241108_DecoppetEtAl_ClassificationOfFusion2Categories.Main

/-! # Clients of the structural comparison theorems

Test a nonsplit cover, a change of field coefficients in the symmetry
group and the cancellation criterion for central actions.
-/

noncomputable section
open CategoryTheory CatLib CatLib.TwoCategory
namespace StructuralTests
open Pointed Structural

/-- The cover gives an actual simple 1-cell over the neutral degree. -/
theorem unit_line :
    ∃ i : GradedTwoVect.delta ℂ (1 : Klein) ⟶ BinaryCover.cover.graded,
      Simple i ∧ IsSummand i := by
  let R := BinaryCover.cover
  have h : ∃ i : GradedTwoVect.delta ℂ (R.p 1) ⟶ R.graded, Simple i ∧ IsSummand i :=
    ⟨R.line 1, R.line_simple 1, R.line_summand 1⟩
  rw [map_one] at h
  exact h

/-- The dimension counts the unique component once, even though the
underlying diagonal category has 512 simple classes. -/
theorem diagonal_count :
    dimension ℂ BinaryCover.cover.Block *
      (Nat.card (SimpleClass BinaryCover.cover.base) : ℂ) ^ 2 = 1 / 4 := by
  rw [BinaryCover.dimension_block, BinaryCover.diagonal_rank]
  norm_num

example {G H A : Type*} [Group G] [Group H] [CommGroup A] {π : G → G → G → G → A}
    (h : IsFourCocycle π) (f : H →* G) :
    IsFourCocycle (fun a b c d => π (f a) (f b) (f c) (f d)) :=
  Pentagon.pullback_cocycle (π := π) h f

/-- The nonzero fourth class dies on a finite group with no section. -/
theorem killed_on_cover :
    Rigidity.restriction ℂˣ BinaryCover.cover.p (Binary.cocycle ℂ).cohomologyClass = 0 ∧
      ¬ ∃ s : Klein →* BinaryCover.cover.E, Function.RightInverse s BinaryCover.cover.p := by
  rw [Rigidity.restriction_apply]
  exact ⟨((Binary.cocycle ℂ).comap BinaryCover.cover.p).cohomologyClass_eq_zero_iff.mpr
    ⟨BinaryCover.cover.j, BinaryCover.cover.boundary⟩,
    fun ⟨s,h⟩ => BinaryCover.nonsplit s h⟩

universe u
variable {k : Type u} [Field k] [CharZero k]

theorem formal_image {G : Type u} [Group G] [Finite G]
    (X : Pentagon.Model G (PowerSeries k)ˣ) :
    (Symmetry.degree X).range =
      (Symmetry.degree (Rigidity.mapModel (Rigidity.residue k) X)).range := by
  ext e
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨Symmetry.formal X x,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := (Symmetry.formal X).surjective y
    exact ⟨x,rfl⟩

variable [IsAlgClosed k]

open CategoryTheory.MonoidalCategory MonoidalLeftAction

/-- Left translation alone detects every nonidentity kernel element.
Triviality here is tested on the action functor, including its maps. -/
theorem faithful_left {G : Type u} [Group G] {π : G → G → G → G → kˣ}
    (R : Resolution π) (n : R.p.ker) :
    Nonempty (actionLeft R.base.carrier (TwistedGradedVec.homogeneousLine R.ratio
      R.ratio_cocycle (R.leftLift n)) ≅ 𝟭 R.base.carrier) ↔ n = 1 := by
  rw [R.trivial_action_iff]
  constructor
  · exact fun h => Subtype.ext h.1
  · rintro rfl
    exact ⟨rfl,fun m => Commute.one_left m.val⟩

theorem cancellation (X Y : Witt.Model k) :
    Related X Y ↔ present X + present Y.reverse = 0 := by
  rw [present_reverse, ← sub_eq_add_neg, sub_eq_zero]
  exact ⟨fun h => Quotient.sound (s := relation k) h, fun h => Quotient.exact h⟩

theorem folded_vacuum (X : Witt.Model k) : Witt.HasLagrangian (X.tensor X.reverse) :=
  (zero_iff _).mp (by rw [present_tensor, present_reverse, add_neg_cancel])

end StructuralTests

#print axioms Condensation.separable
#print axioms Condensation.algebra_separable
#print axioms Condensation.presentation
#print axioms Condensation.equivalent_iff_morita
#print axioms TwoCategory.condenses_iff_separable
#print axioms TwoCategory.loopDim_eq_one_iff
#print axioms TwoCategory.componentDim_componentOf
#print axioms TwoCategory.dimension
#print axioms TwoCategory.dimension_totallyPositive
#print axioms TwoCategory.dimension_eq_zero_iff
#print axioms TwoCategory.dimension_bound
#print axioms TwoCategory.dimension_eq_card_iff_components_twoVect
#print axioms TwoCategory.dimension_eq_sum_components
#print axioms Linked.morita
#print axioms Linked.loopDim_eq
#print axioms Linked.equivalentCenters
#print axioms Biequivalence.dimension_eq
#print axioms Gray.IsFusion.dimension_ne_zero
#print axioms Gray.IsFusion.dimension_of_invertibles
#print axioms Gray.IsFusion.dimension_eq_one_iff_stronglyFusion
#print axioms Gray.IsStronglyFusion.dimension_of_invertibles
#print axioms Gray.IsStronglyFusion.all_invertible_iff
#print axioms ModCat.dimension_eq
#print axioms ModCat.dimension_center
#print axioms ModCat.dimension_twisted
#print axioms ModCat.dimension_graded_mul_twisted
#print axioms GradedTwoVect.dimension_eq
#print axioms Component.connected
#print axioms Component.inclusion_iff
#print axioms Component.reconstructionOfSeparable
#print axioms Gray.MonoidStructure.unitComponent
#print axioms Gray.MonoidStructure.DualPair.right_condenses
#print axioms Gray.MonoidStructure.DualPair.left_condenses
#print axioms Gray.IsFusion.unitComponent
#print axioms Gray.IsFusion.connected_unitComponent
#print axioms Gray.IsFusion.componentReconstruction
#print axioms Gray.IsFusion.regularLoops
#print axioms Gray.IsFusion.regularLoops_functor
#print axioms Gray.IsFusion.reconstruction_iff
#print axioms TwoCategory.generates_iff_linked
#print axioms TwoCategory.DirectSum.simple_inclusion
#print axioms Structural.connected_iff
#print axioms Structural.connected_of_summands
#print axioms Structural.comparison_iff
#print axioms Structural.translation_iff_nondegenerate
#print axioms Structural.translation_iff_loops
#print axioms Structural.related_iff
#print axioms Structural.related_iff_lagrangian
#print axioms Structural.classifyAdd
#print axioms Structural.present_tensor
#print axioms Structural.present_reverse
#print axioms Structural.zero_iff
#print axioms Structural.unique_anisotropic
#print axioms Structural.Twist.projection
#print axioms Structural.Twist.kernel_comm
#print axioms Structural.Twist.boundary
#print axioms Structural.Twist.kernel_size
#print axioms Structural.Resolution.exists_resolution
#print axioms Structural.Resolution.nonsplit
#print axioms Structural.Resolution.monoidal
#print axioms Structural.Resolution.presentation
#print axioms Structural.Resolution.transitive
#print axioms Structural.Resolution.ratio_cocycle
#print axioms Structural.Resolution.weight_eq
#print axioms Structural.Resolution.kernelCosets
#print axioms Structural.Resolution.translate
#print axioms Structural.Resolution.full_support
#print axioms Structural.Resolution.base
#print axioms Structural.Resolution.simple_base
#print axioms Structural.Resolution.neutral
#print axioms Structural.Resolution.shift_label
#print axioms Structural.Resolution.neutralEquivalence
#print axioms Structural.Resolution.neutralLine
#print axioms Structural.Resolution.translatedLine
#print axioms Structural.Resolution.translation
#print axioms Structural.Resolution.permutation_kernel
#print axioms Structural.Resolution.trivial_action_iff
#print axioms Structural.Resolution.localComparison
#print axioms Structural.Resolution.reconstruction
#print axioms Structural.Resolution.reduction
#print axioms Structural.Resolution.compare
#print axioms Structural.Resolution.dimension_block
#print axioms Structural.Resolution.loop_dimension
#print axioms Structural.Resolution.line_summand
#print axioms Structural.Resolution.line_simple
#print axioms Structural.Span.relative
#print axioms Structural.Span.cocycle
#print axioms Structural.Span.stabilizer
#print axioms Structural.BinaryCover.nonsplit
#print axioms Structural.BinaryCover.order
#print axioms Structural.BinaryCover.diagonal_rank
#print axioms Structural.BinaryCover.dimension_block
#print axioms Structural.CentralAction.complete_iff
#print axioms Structural.CentralAction.embedding
#print axioms Structural.CentralAction.equivalence
#print axioms Pointed.Rep.cosets_mk
#print axioms Structural.Rigidity.Sequence.component
#print axioms Structural.Rigidity.Sequence.embed_local
#print axioms Structural.Rigidity.Sequence.orthogonal
#print axioms Structural.Rigidity.Sequence.factor
#print axioms Structural.Rigidity.Sequence.rank
#print axioms Structural.Rigidity.restriction_apply
#print axioms Structural.Rigidity.obstruction_zero_iff
#print axioms Structural.Rigidity.obstruction_retract
#print axioms Structural.Rigidity.strictify
#print axioms Structural.Rigidity.extension_iff
#print axioms Structural.Rigidity.extensionClasses
#print axioms Structural.Rigidity.extensionKernel
#print axioms Structural.Rigidity.finite_extensions
#print axioms Structural.Rigidity.conjugateGauge
#print axioms Structural.Rigidity.obstructed_by_conjugacy
#print axioms Structural.Rigidity.Wreath.sequence
#print axioms Structural.Rigidity.Wreath.order_example
#print axioms Structural.Rigidity.Wreath.klein_no_extension
#print axioms Structural.Rigidity.Marked.finite_marked
#print axioms Structural.Rigidity.Marked.card_marked_le
#print axioms Structural.Rigidity.Marked.obstruction_specializes
#print axioms Structural.Rigidity.Marked.specialize
#print axioms Structural.Rigidity.Marked.formal
#print axioms Structural.Symmetry.ofGauge
#print axioms Structural.Symmetry.mul_gauge
#print axioms Structural.Symmetry.degree
#print axioms Structural.Symmetry.mem_range
#print axioms Structural.Symmetry.kernel
#print axioms Structural.Symmetry.order
#print axioms Structural.Symmetry.finite
#print axioms IsFourCocycle.pow_card
#print axioms Structural.Rigidity.Presentation.rank_eq
#print axioms Structural.Rigidity.Presentation.rank_invariant
#print axioms Structural.Rigidity.exists_root_representative
#print axioms Structural.Rigidity.exists_code
#print axioms Structural.Rigidity.classify_surjective
#print axioms Structural.Rigidity.finite_bounded_rank
#print axioms Structural.Rigidity.lift_model
#print axioms Structural.Rigidity.gauge_same_reduction
#print axioms Structural.Rigidity.lift_gauge
#print axioms Structural.Rigidity.lift_change
#print axioms Structural.Rigidity.reductionEquiv
#print axioms Structural.Rigidity.fourthEquiv
#print axioms Structural.Rigidity.finite_maps
#print axioms Structural.Rigidity.henselianFourth
#print axioms Structural.Rigidity.formal_rigidity
#print axioms Structural.Rigidity.formal_map_rigidity
#print axioms Structural.Rigidity.seriesFourth
#print axioms CatLib.finite_four_cohomology
#print axioms Structural.Symmetry.reduction
#print axioms Structural.Symmetry.formal
#print axioms Structural.Symmetry.formal_degree

#print axioms StructuralTests.unit_line
#print axioms StructuralTests.diagonal_count
#print axioms StructuralTests.killed_on_cover
#print axioms StructuralTests.formal_image
#print axioms StructuralTests.faithful_left
#print axioms StructuralTests.cancellation
#print axioms StructuralTests.folded_vacuum

section Marked
open CategoryTheory.Bicategory
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B : Type u} [Bicategory.{u,u} B] [Strict B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    {G : Gray.MonoidStructure B}

-- Recover both equivalences and the comparison without choosing a Kan model.
example (h : Gray.IsFusion k G) :
    letI := G.braided
    ∃ (D : Gray.CenterDiagram k) (l : D.E ≌ h.toIsMultifusion.CentralLoop)
      (r : D.F ≌ MugerCenter (EndMonoidal G.unit)),
      CatLib.IsFusionCategory k D.E ∧ CatLib.IsFusionCategory k D.F ∧
        Nonempty (l.functor ⋙ h.toIsMultifusion.centerEval ≅ D.π ⋙ r.functor) := by
  obtain ⟨D, m, _, e, f, _⟩ := h.classification
  exact ⟨D, m.centralEquiv, m.transparentEquiv, e, f, ⟨m.square⟩⟩

-- The same class map works over two unrelated diagrams.
example (D D' : Gray.CenterDiagram k) :
    ∃ M : Gray.WittModel k, Nonempty (D.markedSpace ⟶ M.squares D) ∧
      Nonempty (D'.markedSpace ⟶ M.squares D') := by
  obtain ⟨M, hm⟩ := Gray.WittModel.classification k
  exact ⟨M, ⟨(hm D).choose⟩, ⟨(hm D').choose⟩⟩

end Marked

#print axioms Gray.IsMultifusion.transparent_iff_retract
#print axioms Gray.IsMultifusion.centerEval_faithful
#print axioms Gray.IsMultifusion.centerEval_dominant
#print axioms Gray.IsMultifusion.exists_marking
#print axioms Gray.IsMultifusion.Marking.square
#print axioms Gray.IsMultifusion.Marking.restriction
#print axioms Gray.WittModel.classification
#print axioms Gray.IsMultifusion.classification
#print axioms Gray.IsFusion.fusion_centers
#print axioms Gray.IsFusion.classification
