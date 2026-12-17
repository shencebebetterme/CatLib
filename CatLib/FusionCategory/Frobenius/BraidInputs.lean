/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:23:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralStructural
public import CatLib.FusionCategory.Frobenius.StructuralInputs
public import CatLib.FusionCategory.Frobenius.Converse

/-! # From two braid statements to all the diagonal power bounds

All local constructions use a fixed matrix model. In particular the
choice of marked dual depends on the given graded lattice.
-/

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


include h in
theorem two_sided (q : Pairings P) (hr : Pairings.Realizes P q cup cap)
    (r : RibbonStructure P.Space) :
    SumFrame.TwoSided (Partner.extend (Pairings.partner P q)) (unitLine P) r l w :=
  SumFrame.two_sided _ _ r h (crossings P h) (dualBounds P h q hr)
    (SumFrame.twist_word h (crossings P h) r (twist_leaf P h r)) (twist_inv P h r)

end CatLib.Frobenius.BraidCoordinates

namespace CatLib.Frobenius.RecoupledCenter
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter FusionMultiplicity FusionMultiplicity.Rules
open FusionTree BraidCoordinates Contraction DeligneTensorProduct NumberField
open scoped NNReal Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor
  RigidForm.fusion RigidForm.rigid line_simple RecouplingPresentation.monoidal
  RecouplingPresentation.linear braiding braided fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (P : RecouplingPresentation ℂ (Center C)) (p : PivotalStructure C) (hp : p.IsSpherical)
    (q : BraidCoordinates.Pairings P.form) {cup cap : P.I → ℂˣ}



theorem structural_targets (hr : BraidCoordinates.Pairings.Realizes P.form q cup cap) :
    StructuralTargets P p hp cup cap := by
  let S := ofFusion ℂ P.form.Space P.form.Spaceᴹᵒᵖ
  let := SimpleClass.fintype ℂ (FusionProduct ℂ P.form.Space P.form.Spaceᴹᵒᵖ)
  let : P.equiv.functor.Braided := RecoupledCenter.braided P
  intro _ _ w _ hw _ _ d l h
  let t := Partner.extend (BraidCoordinates.Pairings.partner P.form q)
  have hc := crossings P.form h
  have b := BraidCoordinates.two_sided P.form h q hr (ribbon P p hp)
  have hu : (prepared P.form S).frame (𝟙_ _) =
      SumFrame.unit (Exterior.unitIso S (unitLine P.form)) :=
    Presentations.layout_unit (Exterior.presentations S P.form.line (labels P.form).surjective) (Exterior.unitIso S (unitLine P.form))
  exact CentralLift.structural S P.equiv (prepared P.form S) (ribbon P p hp).isSpherical hw
    (factor_ne P p hp) (factor_le P p hp hw) h (unitLine P.form) hu p hp t b hc

def BraidInputs : Prop :=
  HighUnitBraidCharacters ℂ P.form.Space ∧
    ∃ (a : BraidCoordinates.Pairings P.form) (u v : P.I → ℂˣ),
      BraidCoordinates.Pairings.Realizes P.form a u v ∧
      BraidExpansion ℂ (ribbon P p hp) (VacuumArrows P.form u v)

theorem braid_marked (h : BraidInputs P p hp) : MarkedInputs P p hp := by
  obtain ⟨hc,a,u,v,hr,ha⟩ := h
  exact structural_marked P p hp ⟨hc,a,u,v,hr,ha,structural_targets P p hp a hr⟩

theorem braid_spherical (h : BraidInputs P p hp) : SphericalDivisibility p :=
  marked_spherical P p hp (braid_marked P p hp h)

theorem braid_bounded (h : BraidInputs P p hp) (V : C) :
    BoundedDiagonal p V (sumSquares p) :=
  boundedDiagonal_of_sphericalDivisibility p (braid_spherical P p hp h) V

def AllBraidInputs : Prop :=
  ∀ (B : Type 1) [Category.{0} B] [FusionCategory ℂ B] [Fintype (SimpleClass B)]
    (r : PivotalStructure B) (hs : r.IsSpherical),
    BraidInputs (FusionCategory.recouplingPresentation ℂ (Center B)) r hs

theorem all_central_bounds (h : AllBraidInputs) : AllCentralBounds :=
  fun B _ _ _ r hs Z _ => braid_bounded _ r hs (h B r hs) Z.1

theorem braid_divisibility (h : AllBraidInputs) (A : Type*) [Category* A] [FusionCategory ℂ A] :
    Divisibility A :=
  divisibility_of_central_bounds (all_central_bounds h) A

end CatLib.Frobenius.RecoupledCenter
