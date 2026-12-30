/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:30:57 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.PseudoUnitary
public import CatLib.FusionCategory.SuperWitt.UnitarySubgroup
public import CatLib.FusionCategory.Unitarity.CondensationHilbert

/-! # Unitarizability of minimal super-Witt representatives

For any slightly degenerate fusion category one may test its super-Witt
class on the local modules of any single maximal connected étale algebra.
The original category need not be given with a dagger.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory CondensableAlgebraClass TensorCategory GradedHilbert
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

theorem unitarizableSubgroup_le : unitarizableSubgroup ≤ pseudoUnitarySubgroup :=
  AddSubgroup.map_mono Witt.unitarizableSubgroup_le

variable (X : Model ℂ) {A : X.C} [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)

theorem condense_unitaryModel_iff :
    letI := h.1.1
    Nonempty (UnitaryModel (X.condense A h).C) ↔ Nonempty (UnitaryModel (LocalModules A)) := by
  let := h.1.1
  exact ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr
    ⟨localEquivalence X A h⟩).isTensorEquivalent.unitaryModel_iff.symm

theorem mem_unitarizable_iff (a : IsCompletelyAnisotropic ℂ X.C) :
    classOf X ∈ unitarizableSubgroup ↔ Nonempty (UnitaryModel X.C) := by
  rw [mem_unitarizableSubgroup_iff]
  apply representative_iff_minimal X a (fun Y => Nonempty (UnitaryModel Y.C))
  · exact fun _ _ E =>
      ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨E⟩).isTensorEquivalent.unitaryModel
  · exact fun Y p D _ g _ => (condense_unitaryModel_iff Y g).mpr
      (LocalModules.unitaryModel (A := D) g p)

theorem mem_unitarizable_iff_local (m : IsMax (of h)) :
    letI := h.1.1
    classOf X ∈ unitarizableSubgroup ↔ Nonempty (UnitaryModel (LocalModules A)) := by
  rw [condensation X A h, mem_unitarizable_iff _ ((condense_anisotropic_iff X h).mpr m)]
  exact condense_unitaryModel_iff X h

end CatLib.SuperWitt
