/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:06:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MatrixSource
public import CatLib.FusionCategory.Frobenius.RecoupledCenter
public import CatLib.FusionCategory.Frobenius.VacuumPairings
public import CatLib.FusionCategory.Frobenius.SourcePlace
import CatLib.TensorCategory.Pivotal.PivotalIntegrality

/-! # The product source with simultaneous lifts at the graded center -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RecoupledCenter
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter FusionMultiplicity FusionMultiplicity.Rules
open FusionTree BraidCoordinates Contraction
open scoped NNReal Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor
  RigidForm.fusion RigidForm.rigid line_simple RecouplingPresentation.monoidal
  RecouplingPresentation.linear braiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
    (P : RecouplingPresentation ℂ (Center C)) (p : PivotalStructure C) (hp : p.IsSpherical)

def factor : ℂ :=
  let := SimpleClass.fintype ℂ P.form.Space
  ∑ i : SimpleClass P.form.Space, ribbonSimpleDimensionOver ℂ (ribbon P p hp) i ^ 2

theorem factor_ne : factor P p hp ≠ 0 := by
  let := SimpleClass.fintype ℂ P.form.Space
  exact ribbonGlobalDimension_ne_zero_over ℂ _ (modular P p hp)

theorem factor_le {w : AbsoluteValue ℂ ℝ≥0} (hw : IsNonarchimedean w) :
    w (factor P p hp) ≤ 1 := by
  let := SimpleClass.fintype ℂ P.form.Space
  unfold factor
  exact Expansion.integral_le hw (IsIntegral.sum _ fun i _ =>
    (pivotalDimension_isIntegral ℂ _ i.rep).pow 2)

variable {w : AbsoluteValue ℂ ℝ≥0} {cup cap : P.I → ℂˣ} (q : BraidCoordinates.Pairings P.form)
    (hr : BraidCoordinates.Pairings.Realizes P.form q cup cap)
    {d : FusionTree P.I × FusionTree P.I → ℕ} {l : Lattice ℂ P.form.line d}
    (hw : IsNonarchimedean w)
    (h : WordLattice (ribbon P p hp).toBraidingTwist.toPivotal (factor P p hp)
      (moves P.form cup cap) w l)
    (x : ∀ A, SumFrame P.form.line (P.equiv.inverse.obj A))
    {E : Type 1} [Category.{0} E] [FusionCategory ℂ E]
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]

def source : PairSource T w (factor P p hp) :=
  CentralLift.matrixSource T P.equiv (labels P.form).surjective
    (ribbon P p hp).isSpherical hw (factor_ne P p hp) (factor_le P p hp hw) h x
    (Partner.extend (BraidCoordinates.Pairings.partner P.form q))
    (BraidCoordinates.Pairings.mates P.form q hr h) p (fun X _ => dimension P p hp X)

end CatLib.Frobenius.RecoupledCenter
