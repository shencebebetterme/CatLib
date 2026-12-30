/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:30:19 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Numbering
public import CatLib.FusionCategory.FusionMultiplicity.VariableSlots

/-! # Fusion tables of recouplings with variable multiplicities

The chosen upper bound on the number of slots and the associator
coefficients do not enter the resulting fusion table.
-/

@[expose] public section
namespace CatLib.FusionMultiplicity.VariableSlots

variable {I : Type} [Fintype I] [DecidableEq I] {slots : ℕ} [NeZero slots]
  {k : Type} [Field k] {n : ℕ} (D : VariableSlots I slots)
  (A : D.rules.Recoupling k) (e : Fin n ≃ I)

/-- Any numbering of the labels also numbers the actual simples, with
multiplicities given by the original table before extending by zero. -/
theorem categoryTable_numbering :
    categoryTable k (A.numbering e) = fun a b c => D.multiplicity (e a) (e b) (e c) := by
  funext a b c
  exact (A.categoryTable_numbering e a b c).trans (D.slots_card (e a) (e b) (e c))

/-- Compare with a prescribed fusion table by identifying the input
multiplicities, without counting the padded slots again. -/
theorem categoryTable_of_multiplicity {t : FusionTable n}
    (agree : ∀ a b c, D.multiplicity (e a) (e b) (e c) = t a b c) :
    categoryTable k (A.numbering e) = t := by
  rw [D.categoryTable_numbering A e]
  exact funext fun a => funext fun b => funext (agree a b)

end CatLib.FusionMultiplicity.VariableSlots
