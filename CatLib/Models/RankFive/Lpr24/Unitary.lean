/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:44:56 +08:00
-/
module

public import CatLib.Models.RankFive.Lpr24.Category
public import CatLib.FusionCategory.FusionMultiplicity.Unitary
public import CatLib.Models.GradedHilbert.MarkedTable

/-! # A unitary realization of the LPR24 category -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Lpr24
open FusionMultiplicity Cyclotomic24

theorem adjoint (a b c d : Label) (p q : Path Label (Fin 1)) :
    star (recoupling.F a b c d p q) = recoupling.G a b c d p q := by
  change star (channels.supported (symbols.F Sparse.val 6) a b c d p q) =
    channels.supported (symbols.G Sparse.val 6) a b c d p q
  rw [evaluation.forward channels, evaluation.inverse channels]
  unfold VariableSlots.supported
  split <;> simp [symbols]

/-- Each admissible trivalent basis is already orthonormal. -/
def unitaryModel : GradedHilbert.UnitaryModel Category :=
  Hilbert.ofWeightedRecoupling (fun _ _ _ => 1) recoupling
    (fun _ => rfl) (fun _ => rfl)
    (fun a b c d p q => by simpa [Hilbert.pathRatio] using adjoint a b c d p q)

/-- The graded Hilbert space model with its transported identification. -/
def unitaryRealization : FusionTable.Realization.{1, 0} ℂ (table_laws .lpr24) :=
  (table_laws .lpr24).unitaryRealization realization.identification unitaryModel

theorem unitary_table :
    categoryTable ℂ unitaryRealization.identification.indices = RankFive.table .lpr24 :=
  (table_laws .lpr24).unitary_table realization.identification unitaryModel

end CatLib.RankFive.Lpr24
