/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:49:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidInputs
public import CatLib.FusionCategory.Frobenius.DirectedClosure

/-! # Power bounds from the directed closure problem and high characters -/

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
set_option maxHeartbeats 650000

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (P : RecouplingPresentation ℂ (Center C)) (p : PivotalStructure C) (hp : p.IsSpherical)

open Alexander

def DirectedInputs : Prop :=
  HighUnitBraidCharacters ℂ P.form.Space ∧ DirectedClosure (ribbon P p hp)

theorem directed_spherical (h : DirectedInputs P p hp) : SphericalDivisibility p := by
  let r := ribbon P p hp
  let q := BraidCoordinates.Pairings.oriented P.form r
  obtain ⟨u,v,hr⟩ := BraidCoordinates.Pairings.scalars P.form q
  obtain ⟨d,hd⟩ := BraidCoordinates.Pairings.admits P.form q r
    (BraidCoordinates.Pairings.normalized P.form r) hr
  exact marked_spherical_of_links P p hp q hr (Alexander.integral_links (C := P.form.Space) r (R := VacuumArrows P.form u v) h.2 h.1 d hd)
    (marked_targets P p hp q hr (structural_targets P p hp q hr))

theorem directed_bounded (h : DirectedInputs P p hp) (V : C) :
    BoundedDiagonal p V (sumSquares p) :=
  boundedDiagonal_of_sphericalDivisibility p (directed_spherical P p hp h) V

def AllDirectedInputs : Prop :=
  ∀ (B : Type 1) [Category.{0} B] [FusionCategory ℂ B] [Fintype (SimpleClass B)]
    (r : PivotalStructure B) (hs : r.IsSpherical),
    DirectedInputs (FusionCategory.recouplingPresentation ℂ (Center B)) r hs

theorem directed_bounds (h : AllDirectedInputs) : AllCentralBounds :=
  fun B _ _ _ r hs Z _ => directed_bounded _ r hs (h B r hs) Z.1

theorem directed_divisibility (h : AllDirectedInputs) (A : Type*) [Category* A] [FusionCategory ℂ A] :
    Divisibility A := by
  apply divisibility_of_spherical
  intro B _ _ _ r hs
  exact directed_spherical _ r hs (h B r hs)

end CatLib.Frobenius.RecoupledCenter
