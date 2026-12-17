/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:46:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GradedCoherence
public import CatLib.FusionCategory.Frobenius.SumDuality
public import CatLib.FusionCategory.Frobenius.VacuumPairings

/-! # Duality estimates at every presented object of the graded category -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter FusionMultiplicity FusionMultiplicity.Rules
open FusionTree FusionTree.Exterior
open scoped NNReal Classical
attribute [local instance] RigidForm.fusion RigidForm.rigid line_simple FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (P : N.RigidForm ℂ) [BraidedCategory P.Space] {cup cap : I → ℂˣ}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ P.line d}
    {p : PivotalStructure P.Space} {δ : ℂ} {w : AbsoluteValue ℂ ℝ≥0}
    (h : WordLattice p δ (BraidCoordinates.moves P cup cap) w l)

variable (q : Pairings P) (hr : Pairings.Realizes P q cup cap)
include h hr in
theorem dualBounds : SumFrame.DualBounds (Partner.extend (Pairings.partner P q)) (unitLine P) l w where
  cup i := by
    simp only [unitLine,Iso.refl_hom,Category.id_comp]
    exact (SmallPartner.extend h (Pairings.partner P q) (Pairings.small P q hr h) i).1
  eval i := by
    simp only [unitLine,Iso.refl_inv]
    exact (SmallPartner.extend h (Pairings.partner P q) (Pairings.small P q hr h) i).2

end CatLib.Frobenius.BraidCoordinates
