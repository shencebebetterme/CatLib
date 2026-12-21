/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:48:19 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeRigidRight
public import CatLib.TensorCategory.Center.RelativeDimensionLimits
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Inverting a relative central object without rigidity of the test category -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter
open CategoryTheory MonoidalCategory RelativeHalfBraiding
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] (Z : RelativeCenter F) (Y : D) [ExactPairing Z.1 Y]
    (h : IsTensorInvertible Z.1)

include h in
theorem mate_iso (T : C) : IsIso (mate (Y := Y) (Z.2.β T)) := by
  let := h.isEquivalence_tensorRight
  let := (h.pairing_isIso Y).1
  suffices IsIso ((tensorRight Z.1).map (mate (Y := Y) (Z.2.β T))) from
    isIso_of_reflects_iso _ (tensorRight Z.1)
  change IsIso (mate (Y := Y) (Z.2.β T) ▷ Z.1)
  have a : IsIso (mateCap (Y := Y) (Z.2.β T)) := by unfold mateCap; infer_instance
  rw [← mate_evaluation] at a
  exact (isIso_comp_right_iff _ _).mp a

def inverse : RelativeCenter F := ⟨Y,Z.2.rightDualOfMate Y (Z.mate_iso Y h)⟩

@[instance_reducible] def inversePairing : ExactPairing Z (Z.inverse Y h) :=
  rightPairingOfMate Z Y (Z.mate_iso Y h)

include h Y in
theorem invertible_of_pairing : IsTensorInvertible Z := by
  let := Z.inversePairing Y h
  obtain ⟨a,b⟩ := h.pairing_isIso Y
  have : IsIso ((forget F).map (ε_ Z (Z.inverse Y h))) := a
  have : IsIso ((forget F).map (η_ Z (Z.inverse Y h))) := b
  exact (isTensorInvertible_iff_pairing_isIso Z (Z.inverse Y h)).mpr
    ⟨isIso_of_reflects_iso _ (forget F),isIso_of_reflects_iso _ (forget F)⟩

end CatLib.RelativeCenter
