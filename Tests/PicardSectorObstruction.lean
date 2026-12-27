/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:44:30 +08:00
-/
import CatLib.FusionCategory.Grading.PicardSectorObstruction
import CatLib.FusionCategory.Grading.CircleObstruction

/-! A lift class determines a graded product system and a circle obstruction. -/

open CategoryTheory CatLib CatLib.BraidedAutEquivClass CatLib.BraidedAutEquivClass.LiftClasses
open CatLib.CircleCohomology
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    {H : Type} [Group H] [Finite H]
    {ρ : ULift.{1} H →* BraidedAutEquivClass ℂ C} (nd : IsMugerNondegenerate C)
    (x : LiftClasses ρ)

local notation "ι" => (MulEquiv.toMonoidHom (MulEquiv.symm MulEquiv.ulift) : H →* ULift H)

example (P : PicardMultiplication ℂ H C) (p : HasSectors nd ι x P) :
    (scalarEquiv H 3).symm (sectorObstruction₄ nd ι x) = P.circleObstruction₄ p.hasReassociation := by
  rw [p.sectorObstruction₄_eq p.hasReassociation.choose_spec]
  rfl

example (h : sectorObstruction₄ nd ι x = 0) :
    ∃ P : PicardMultiplication ℂ H C, HasSectors nd ι x P ∧
      Nonempty (AddTorsor (groupCohomology (trivialAssociatorCoefficients H Circle) 3)
        (PicardMultiplication.CoherentReassociation.Classes P)) := by
  obtain ⟨P,p⟩ := exists_sectors nd ι x
  exact ⟨P,p,⟨(p.coherent_iff.mpr h).some.circleTorsor⟩⟩

example :
    sectorObstruction₄ nd ι x = 0 ↔
    ∃ (P : PicardMultiplication ℂ H C) (_ : HasSectors nd ι x P)
      (a : P.Reassociation) (_ : P.CompatibleReassociation a),
        ∃ s, Nonempty ((P.homogeneousGrading a).FusionRealization s) := by
  constructor
  · intro h
    obtain ⟨P,p⟩ := exists_sectors nd ι x
    obtain ⟨a,ha⟩ := p.hasReassociation
    exact ⟨P,p,a,ha,(p.sectorObstruction₄_eq_zero_iff ha).mp h⟩
  · rintro ⟨P,p,a,ha,h⟩
    exact (p.sectorObstruction₄_eq_zero_iff ha).mpr h
