/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:40:01 +08:00
-/
import papers.P20261216_Shen_PivotalHeight.Main
import Lean.Util.CollectAxioms

/-! # Client checks for the pivotal-height reader -/

open CategoryTheory CatLib CatLib.PivotalHeight

noncomputable section
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

example (p : PivotalStructure C) {r : ℕ} (h : pivotalHeight C = r) :
    2 ^ r ∣ orderOf (pivotalSlopeAut ℂ p) := by
  rw [orderOf_pivotalSlopeAut]
  exact pivotalHeight_dvd C h.ge p

example (r : ℕ) : (RootCover.step C r).Full := inferInstance
example (r : ℕ) : (RootCover.step C r).Faithful := inferInstance
example (r : ℕ) : (RootCover.step C r).Monoidal := inferInstance
example : (RootCover.normalizedFunctor C 1).IsEquivalence := inferInstance

end

-- Neither assertion takes a seed category or a realization hypothesis.
example : ∃ (n : ℕ) (H : Type) (_ : Group H) (_ : Finite H),
    ∀ r ∈ ({0,1,⊤} : Finset ℕ∞), ∃ M : Model,
      M.height = r ∧ M.rank = n ∧ Nonempty (M.group ≃* H) :=
  theorem_B_simultaneous _

example : ∃ d : ℕ, 0 < d ∧ UniversalRank d := universality

-- These statements must be usable without a prescribed WZW extension,
-- gluing witness or nonpivotal input.
example : ∃ M : Model, M.rank = 24 ∧ M.height = 1 ∧
    Nat.card (PivotalStructure M.C) = 2 ∧
    (∀ p : PivotalStructure M.C, orderOf (pivotalSlopeAut ℂ p) = 2) ∧
    ¬ AdmitsSphericalStructure M.C := theorem_10_4

example : IsLeast {d | DirectRank d} 24 := theorem_10_4_minimal

example (r : ℕ) : ∃ M : Model, M.rank = 24 * 2^r ∧ M.height = r ∧
    Nat.card (PivotalStructure M.C) = 2^r ∧
    ∀ p : PivotalStructure M.C, orderOf (pivotalSlopeAut ℂ p) = 2^r := theorem_10_6 r

example : ∃ M : Model, M.rank = 48 ∧ M.height = ⊤ ∧
    Subsingleton M.group ∧ Subsingleton M.marked ∧ UniversalRank 48 :=
  proposition_10_5_equality

example : UniversalRank 48 := corollary_1_1

#print axioms theorem_A_characters
#print axioms theorem_A_slope
#print axioms theorem_A
#print axioms theorem_A_intrinsic
#print axioms theorem_A_trichotomy
#print axioms theorem_B
#print axioms hierarchy
#print axioms finite_hierarchy
#print axioms theorem_B_infinitely_many
#print axioms theorem_B_simultaneous
#print axioms theorem_C
#print axioms theorem_C_trivial
#print axioms theorem_D
#print axioms theorem_D_even
#print axioms proposition_4_1
#print axioms theorem_5_7
#print axioms theorem_5_7_rank
#print axioms proposition_10_1
#print axioms lemma_10_2
#print axioms proposition_10_3
#print axioms proposition_10_3_gluing
#print axioms theorem_10_4
#print axioms theorem_10_4_minimal
#print axioms proposition_10_5
#print axioms pointed_bounds
#print axioms lin_zheng
#print axioms proposition_10_5_equality
#print axioms theorem_10_6
#print axioms Direct.dimension_zero
#print axioms corollary_1_1
#print axioms corollary_1_1_cyclic
#print axioms CatLib.WZW.ExceptionalFour.exists_adjoint
#print axioms CatLib.WZW.SpecialLinearFour.exists_ising_branches

-- Fail on any nonstandard axiom, including an admitted proof, in the
-- exported declarations of the reader and the imported subject modules.
open Lean in
run_cmd do
  let env ← getEnv
  let roots := [`papers.P20261216_Shen_PivotalHeight, `CatLib.FusionCategory.Sphericalization,
    `CatLib.FusionCategory.ModularHeight, `CatLib.FusionCategory.Dimension.SlopeOrder,
    `CatLib.FusionCategory.Grading.SmallRank, `CatLib.FusionCategory.Grading.TrivialOfCenter,
    `CatLib.FusionCategory.Grading.UniversalIndex, `CatLib.GroupTheory.TwoHeight,
    `CatLib.GroupTheory.TwoHeightAbelianization, `CatLib.GroupTheory.AbelianizationQuotient,
    `CatLib.GroupTheory.SimultaneousHeights,
    `CatLib.FusionCategory.Grading.SlopeNormalization, `CatLib.FusionCategory.Grading.SlopeRank,
    `CatLib.GroupTheory.CyclicMetric, `CatLib.GroupTheory.CyclicMetricCoset,
    `CatLib.GroupTheory.CyclicMetricSubgroup, `CatLib.FusionCategory.Center.BranchGram,
    `CatLib.FusionCategory.Center.BranchGramProduct, `CatLib.FusionCategory.Center.BranchGramVacuum,
    `CatLib.FusionCategory.Witt.Diagonal, `CatLib.FusionCategory.Witt.Gluing,
    `CatLib.FusionCategory.Witt.GluingBoth, `CatLib.FusionCategory.Witt.GluingDiagonal,
    `CatLib.FusionCategory.Witt.GluingFactor, `CatLib.FusionCategory.Witt.GluingTransport,
    `CatLib.FusionCategory.Witt.ProductRibbon, `CatLib.FusionCategory.Witt.ProductRibbonDescent,
    `CatLib.Models.WZW.SpecialLinearFour, `CatLib.Models.WZW.ExceptionalFour,
    `CatLib.Models.WZW.SymplecticFour.AdjointBranches, `CatLib.Models.WZW.SymplecticFour.IsingBranches,
    `CatLib.Models.WZW.SymplecticFour.IsingGalois, `CatLib.LinearAlgebra.AdjacencyEigenvector,
    `CatLib.LinearAlgebra.CliffordMatrices, `CatLib.LinearAlgebra.Cauchy,
    `CatLib.FusionCategory.BraidedOperator.ChannelTrace,
    `CatLib.FusionCategory.BraidedOperator.Transpose]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless roots.any (·.isPrefixOf mod) do continue
    for name in data.constNames do
      if (env.setExporting true).find? name |>.isNone then continue
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
      count := count + 1
  if count == 0 then throwError "No declarations found for the pivotal height audit"
  logInfo m!"Checked axiom dependencies of {count} exported declarations."
