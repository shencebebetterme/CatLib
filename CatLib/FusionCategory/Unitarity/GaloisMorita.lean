/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:05:10 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Galois
public import CatLib.FusionCategory.Unitarity.Morita
public import CatLib.FusionCategory.Witt.CenterPositivity

/-! # Scalar conjugation, unitarizability and the Drinfeld center

A change of scalars on the underlying category changes scalar multiplication
on central morphisms in the same way. The center therefore detects the
existence of a unitary or pseudo-unitary conjugate.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TensorCategory GradedHilbert
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]

/-- Taking the center detects unitarizability throughout the scalar orbit. -/
theorem HasUnitaryConjugate.center_iff :
    letI := FusionCategory.center ℂ C
    HasUnitaryConjugate (Center C) ↔ HasUnitaryConjugate C := by
  let := FusionCategory.center ℂ C
  apply exists_congr
  intro σ
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  exact UnitaryModel.center_iff (C := C)

/-- Pseudo-unitarity of a scalar conjugate can likewise be tested on the center. -/
theorem HasPseudoUnitaryConjugate.center_iff :
    letI := FusionCategory.center ℂ C
    HasPseudoUnitaryConjugate (Center C) ↔ HasPseudoUnitaryConjugate C := by
  let := FusionCategory.center ℂ C
  apply exists_congr
  intro σ
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  exact pseudoUnitary_center_iff C

/-- The same Galois element witnesses unitarizability on either side
of the Morita center criterion. -/
theorem HaveEquivalentCenters.hasUnitaryConjugate_iff (h : HaveEquivalentCenters ℂ C D) :
    HasUnitaryConjugate C ↔ HasUnitaryConjugate D := by
  apply exists_congr
  intro σ
  have e := h.conjugateScalars σ.toRingEquiv
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  let := FusionCategory.conjugate (C := D) σ.toRingEquiv
  exact e.unitaryModel_iff

theorem HaveEquivalentCenters.hasPseudoUnitaryConjugate_iff (h : HaveEquivalentCenters ℂ C D) :
    HasPseudoUnitaryConjugate C ↔ HasPseudoUnitaryConjugate D := by
  obtain ⟨e⟩ := h.nonempty_linearBraidedEquivalence
  let := FusionCategory.center ℂ C
  let := FusionCategory.center ℂ D
  have q : IsTensorEquivalent ℂ (Center C) (Center D) :=
    (isTensorEquivalent_iff ℂ _ _).mpr ⟨e.equiv, inferInstance, e.additive, e.linear⟩
  exact (HasPseudoUnitaryConjugate.center_iff (C := C)).symm.trans
    (q.hasPseudoUnitaryConjugate_iff.trans (HasPseudoUnitaryConjugate.center_iff (C := D)))

end CatLib
