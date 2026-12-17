/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:04:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RecoupledPivot
public import CatLib.FusionCategory.Frobenius.CentralFitted

/-! # Reduction to half-braidings and two-sided duality on the fixed matrix products -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RecoupledCenter
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter FusionMultiplicity FusionMultiplicity.Rules
open FusionTree BraidCoordinates Contraction DeligneTensorProduct NumberField
open scoped NNReal Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor
  RigidForm.fusion RigidForm.rigid line_simple RecouplingPresentation.monoidal
  RecouplingPresentation.linear braiding braided fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (P : RecouplingPresentation ℂ (Center C)) (p : PivotalStructure C) (hp : p.IsSpherical)
    (q : BraidCoordinates.Pairings P.form) {cup cap : P.I → ℂˣ}


def StructuralTargets (cup cap : P.I → ℂˣ) : Prop :=
  let S := ofFusion ℂ P.form.Space P.form.Spaceᴹᵒᵖ
  let T := ofFusion ℂ C Cᴹᵒᵖ
  let := SimpleClass.fintype ℂ (FusionProduct ℂ P.form.Space P.form.Spaceᴹᵒᵖ)
  ∀ v ∈ exceptionalPlaces p, ∀ w : AbsoluteValue ℂ ℝ≥0,
    (∀ z : pivotalDimensionField p, (w (z : ℂ) : ℝ) = v z) →
    ∀ hw : IsNonarchimedean w, HasSphericalCompleteness w → Function.Surjective w →
    ∀ (d : FusionTree P.I × FusionTree P.I → ℕ) (l : Lattice ℂ P.form.line d)
      (h : WordLattice (ribbon P p hp).toBraidingTwist.toPivotal (factor P p hp)
        (moves P.form cup cap) w l),
    CentralLift.Structural S T P.equiv (prepared P.form S)
      (ribbon P p hp).isSpherical hw (factor_ne P p hp) (factor_le P p hp hw) h p

theorem marked_targets (hr : BraidCoordinates.Pairings.Realizes P.form q cup cap)
    (hs : StructuralTargets P p hp cup cap) : MarkedTargets P p hp q cup cap := by
  let S := ofFusion ℂ P.form.Space P.form.Spaceᴹᵒᵖ
  let T := ofFusion ℂ C Cᴹᵒᵖ
  let := SimpleClass.fintype ℂ (FusionProduct ℂ P.form.Space P.form.Spaceᴹᵒᵖ)
  let := SimpleClass.fintype ℂ P.form.Space
  let := P.equiv.inverseMonoidal
  intro v hv w he hw ht hu d l h
  let x (A : Center C) := (BraidCoordinates.presentations P.form).frame (P.equiv.inverse.obj A)
  exact CentralLift.fitted S T P.equiv (prepared P.form S) (ribbon P p hp).isSpherical hw
    (factor_ne P p hp) (factor_le P p hp hw) h (unitLine P.form)
    (associators P.form h) (unitors P.form h)
    (Partner.extend (BraidCoordinates.Pairings.partner P.form q))
    (dualBounds P.form h q hr) p (x (centralGenerator C)) (fun j => x j.rep)
    (coherent P.form h S (ribbon P p hp).isSpherical hw (factor_ne P p hp) (factor_le P p hp hw))
    (hs v hv w he hw ht hu d l h) (pivot P p hp q hr hw h _)

def StructuralInputs : Prop :=
  HighUnitBraidCharacters ℂ P.form.Space ∧
    ∃ (a : BraidCoordinates.Pairings P.form) (u v : P.I → ℂˣ),
      BraidCoordinates.Pairings.Realizes P.form a u v ∧
      BraidExpansion ℂ (ribbon P p hp) (VacuumArrows P.form u v) ∧ StructuralTargets P p hp u v

theorem structural_marked (hi : StructuralInputs P p hp) : MarkedInputs P p hp := by
  obtain ⟨hc,a,u,v,hr,ha,hs⟩ := hi
  exact ⟨hc,a,u,v,hr,ha,marked_targets P p hp a hr hs⟩

def AllStructuralInputs : Prop :=
  ∀ (B : Type 1) [Category.{0} B] [FusionCategory ℂ B] [Fintype (SimpleClass B)]
    (r : PivotalStructure B) (hs : r.IsSpherical),
    StructuralInputs (FusionCategory.recouplingPresentation ℂ (Center B)) r hs

theorem structural_divisibility (h : AllStructuralInputs) (A : Type*) [Category* A] [FusionCategory ℂ A] :
    Divisibility A :=
  marked_divisibility (fun B _ _ _ r hs => structural_marked _ r hs (h B r hs)) A

end CatLib.Frobenius.RecoupledCenter
