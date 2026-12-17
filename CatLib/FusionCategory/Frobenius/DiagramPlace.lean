/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:48:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagramCriterion
public import CatLib.FusionCategory.Frobenius.WordPlace

/-! # Integral word norms from closed diagrams with scaled loops -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory Filter FusionMultiplicity FusionMultiplicity.Rules
open Reynolds UltraLimit FusionTree
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

attribute [local instance] RigidForm.fusion RigidForm.rigid line_simple

variable {I M J : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (P : N.RigidForm ℂ)
    (B : J → BraidedCategory P.Space)
    [Finite J] (cup cap : I → ℂˣ)
    {d : FusionTree I × FusionTree I → ℕ} (base : Lattice ℂ P.line d)
    (p : PivotalStructure P.Space) (δ : ℂ)

open NumberField
variable {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinitePlace K)

theorem word_lattice_of_diagrams (hδ : δ ≠ 0) (w : AbsoluteValue ℂ ℝ≥0)
    (hw : ∀ a : K, (w (a : ℂ) : ℝ) = v a) (hi : w δ ≤ 1)
    (h : LocalTensor.DiagramBounds (wordTensors P B cup cap base p δ) δ w) :
    ∃ t : AbsoluteValue ℂ ℝ≥0, (∀ a : K, (t (a : ℂ) : ℝ) = v a) ∧ t δ = w δ ∧
      IsNonarchimedean t ∧ HasSphericalCompleteness t ∧ Function.Surjective t ∧
      ∃ l : Lattice ℂ P.line d, WordLattice p δ (structuralArrows P B cup cap) t l :=
  word_lattice_at_place P B cup cap base p δ v hδ w hw
    (LocalTensor.contraction_bounds _ δ w (nonarchimedean_of_finitePlace v w hw) hδ hi h)

end CatLib.Frobenius.BraidCoordinates
