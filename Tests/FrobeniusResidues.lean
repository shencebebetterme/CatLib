/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:32:31 +08:00
-/
import CatLib.FusionCategory.Frobenius.CoverDuality
import CatLib.FusionCategory.Frobenius.FiniteDetection
import Lean.Util.CollectAxioms

/-! Regression checks for the one-puncture criterion. -/

open CatLib.Frobenius.External.Companion

example {B V K : Type} [Group B] [TopologicalSpace B]
    [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
    {α : Representation ℂ B V} {t : B} {D : Set B} (m : t ∈ D) :
    residuesAt κ α D t = ⊥ := by
  apply bot_unique
  rintro _ ⟨z,h,rfl⟩
  exact h _ m

example {B K : Type} [Group B] [TopologicalSpace B] [NormedField K]
    (κ : ℂ →+* K) (D : Set B) : ScalarRelation κ D 1 := by
  intro f _ h _
  exact add_left_cancel ((h 1 1).symm.trans (by rw [one_mul,add_zero]))

open Lean in
run_cmd do
  for name in [``InvariantForm.unit_residue, ``InvariantForm.residue_zero, ``residue_eigenvector,
      ``NormalInclusion.stable_residue, ``NormalInclusion.reciprocal_of_residue,
      ``FreeAt.presentation, ``FreeAt.induction_on, ``FreeAt.assign, ``FreeAt.finite_classes,
      ``CyclicRelation.scalar, ``CoverResidues.detects, ``exists_reduction, ``normalize_defect,
      ``FreeAt.congruent, ``FreeAt.primitive, ``FreeAt.residue_span, ``ResidueQuotient.pull,
      ``NormalInclusion.residue_lower, ``NormalInclusion.unramified_quotient,
      ``WeightSource.bound, ``FrobeniusMap.weightSource, ``KernelInclusion.shapiro_classes,
      ``KernelInclusion.weights, ``KernelInclusion.restrict_eigen,
      ``NormalInclusion.tame_eval, ``NormalInclusion.small_extension, ``KernelInclusion.lower,
      ``independent_mod, ``span_mod, ``adicCocycles.nonzero_mod, ``degree_mod,
      ``ArithmeticAction.geometric_test, ``NormalInclusion.detect, ``FrobeniusMap.finite_target] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
