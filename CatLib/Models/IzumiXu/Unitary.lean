/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:03:15 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Unitary
public import CatLib.Models.IzumiXu.Category

/-! # Unitarity of both C₃ near-group solutions

The inverse entries use complex conjugation on the common integral
coordinates. No change of length on trivalent bases is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu
open FusionMultiplicity Coeff

variable (s : Branch)

theorem star_omega : star omega = -1 - omega := by
  simp [omega,star_mul']
  ring

theorem star_value (x : R) : star (value s x) = value s (conj x) := by
  rw [value,star_add,star_mul',star_omega]
  simp [value,conj,Coeff.realPart,ground]
  ring

theorem adjoint (a b c d : Label) (p q : Path Label (Fin s.mult)) :
    star ((recoupling s).F a b c d p q) = (recoupling s).G a b c d p q := by
  change star ((channels s).supported (F s) a b c d p q) =
    (channels s).supported (G s) a b c d p q
  unfold F G
  rw [(evaluation s).forward, (evaluation s).inverse]
  unfold VariableSlots.supported
  split <;> simp [star_value,symbols,inverseNumerator]

def unitaryModel : GradedHilbert.UnitaryModel (Category s) :=
  Hilbert.ofWeightedRecoupling (fun _ _ _ => 1) (recoupling s)
    (fun _ => rfl) (fun _ => rfl)
    (fun a b c d p q => by simpa [Hilbert.pathRatio] using adjoint s a b c d p q)

end CatLib.IzumiXu
