/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:51:51 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Unitary
public import CatLib.Models.TwoDTwo.Category
public import CatLib.Models.RankFour.Unitary

/-! # A unitary tensor model of the 2D2 realization -/

@[expose] public section
noncomputable section
namespace CatLib.TwoDTwo
open FusionMultiplicity Coeff

@[simp] theorem star_value (x : R) : star (value x) = value x := by
  simp [value, ground, star_mul']

theorem adjoint (a b c d : Label) (p q : Path Label (Fin 2)) :
    star (recoupling.F a b c d p q) = recoupling.G a b c d p q := by
  change star (channels.supported (symbols.F value 2) a b c d p q) =
    channels.supported (symbols.F value 2) a b c d p q
  rw [evaluation.forward channels]
  simp

/-- The original slot bases are already orthonormal. -/
def unitaryModel : GradedHilbert.UnitaryModel Category :=
  Hilbert.ofWeightedRecoupling (fun _ _ _ => 1) recoupling
    (fun _ => rfl) (fun _ => rfl)
    (fun a b c d p q => by simpa [Hilbert.pathRatio] using adjoint a b c d p q)

theorem unitary_represents : RankFour.Model.evenPart2D2.Represents unitaryModel.Category :=
  @RankFour.Model.Represents.unitary Category _ fusionStructure .evenPart2D2
    ⟨realization.identification⟩ unitaryModel

end CatLib.TwoDTwo
