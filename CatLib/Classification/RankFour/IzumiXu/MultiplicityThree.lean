/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:47:05 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.ScalarSystem
public import CatLib.Classification.RankFour.IzumiXu.ModelParameters
public import CatLib.FusionCategory.NearGroup.ScalarComparison

/-! # Completeness at multiplicity three -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification
open CategoryTheory FusionMultiplicity
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable (s : Branch)

/-- The single copy of each of the three Weyl characters. -/
def single : Group × Unit ≃ Slots .three := Equiv.prodUnique _ _

/-- The scalar system gives one tensor class for each phase and vacuum.
Inverting the group labels interchanges the two remaining coefficients. -/
theorem complete_three : Complete .three single where
  sign h := h.scalar_sign h.vac h.sign h.mass
  equivalent h g vac pair := by
    obtain ⟨f,z⟩ := Single.orbit_eq
      (h.scalar_equations h.vac h.sign h.mass)
      (g.scalar_equations g.vac g.sign g.mass) vac pair
    exact h.toWeylForm.congr g.toWeylForm h.vac f z

end CatLib.IzumiXu.Classification
