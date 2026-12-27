/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:16:34 +08:00
-/
module

public import CatLib.GroupTheory.CircleCocycles
public import CatLib.FusionCategory.Grading.PicardObstruction
public import CatLib.FusionCategory.Grading.PicardReassociationTorsor
public import CatLib.TensorCategory.Extension.CoefficientTransport

/-! # The circle-valued pentagon obstruction and associator torsor

For a system of complex bimodule products the phase of its pentagon defect
already decides whether coherent reassociations exist. Circle-valued twists
act simply transitively on their classes modulo scalar tensorators.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory CircleCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G] {B : Type 1} [Category.{0} B] [FusionCategory ℂ B]
    {P : PicardMultiplication ℂ G B} {a : P.Reassociation}

/-- Taking phases of the scalar ratios preserves the four-cocycle equation. -/
theorem CompatibleReassociation.circleDefect (h : P.CompatibleReassociation a) :
    IsFourCocycle (fun g l r s => circlePhase (h.defect g l r s)) := by
  intro g l r s t
  simpa only [map_mul] using congrArg circlePhase (h.hasDefect.cocycle g l r s t)

variable [Finite G]

/-- The fourth obstruction with unit-circle coefficients. -/
def circleObstruction₄ (P : PicardMultiplication ℂ G B) (w : P.HasReassociation) :
    groupCohomology (trivialAssociatorCoefficients G Circle) 4 :=
  (scalarEquiv G 3).symm (P.obstruction₄ w)

/-- Every compatible family computes the same circle-valued obstruction. -/
theorem circleObstruction₄_eq (w : P.HasReassociation) (h : P.CompatibleReassociation a) :
    P.circleObstruction₄ w = h.circleDefect.cohomologyClass := by
  rw [circleObstruction₄, obstruction₄_eq w h]
  exact scalarEquiv_four h.hasDefect.cocycle h.circleDefect

theorem circleObstruction₄_eq_zero_iff (w : P.HasReassociation) :
    P.circleObstruction₄ w = 0 ↔ Nonempty P.CoherentReassociation := by
  rw [circleObstruction₄, (scalarEquiv G 3).symm.map_eq_zero_iff]
  exact w.choose_spec.nonempty_coherent_iff.symm

namespace CoherentReassociation
variable (b : P.CoherentReassociation)

/-- The remaining associator choices form a torsor under H³(G,U(1)). -/
@[instance_reducible] def circleTorsor :
    AddTorsor (groupCohomology (trivialAssociatorCoefficients G Circle) 3) (Classes P) :=
  CoefficientTransport.torsor (scalarEquiv G 2).symm b.torsor

/-- The circle action scales every component by the specified phase. -/
theorem circle_vadd_mk (c : P.CoherentReassociation) {z : G → G → G → Circle}
    (hz : IsAssociatorCocycle z) :
    letI := b.circleTorsor
    hz.cohomologyClass +ᵥ classOf c = classOf (c.twist (hz.map Circle.toUnits)) := by
  let := b.torsor
  change (scalarEquiv G 2) hz.cohomologyClass +ᵥ classOf c = _
  rw [scalarEquiv_three]
  exact b.vadd_mk c _

/-- Translation by an arbitrary third class is equivalent to a circle-valued
cocycle twist followed by a scalar tensorator of the identity. -/
theorem circle_vadd_eq_iff (c d : P.CoherentReassociation)
    (x : groupCohomology (trivialAssociatorCoefficients G Circle) 3) :
    letI := b.circleTorsor
    x +ᵥ classOf c = classOf d ↔
      ∃ (z : G → G → G → Circle) (hz : IsAssociatorCocycle z), hz.cohomologyClass = x ∧
        ∃ q, P.TensoratorCommutes (c.twist (hz.map Circle.toUnits)).val d.val q := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := exists_associatorCocycle_of_class x
    exact ⟨z,hz,rfl,(classOf_eq_iff _ _).mp ((b.circle_vadd_mk c hz).symm.trans h)⟩
  · rintro ⟨z,hz,rfl,h⟩
    exact (b.circle_vadd_mk c hz).trans ((classOf_eq_iff _ _).mpr h)

end CoherentReassociation
end CatLib.PicardMultiplication
