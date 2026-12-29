/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:41:25 +08:00
-/
module

public import CatLib.Models.NearGroupFour.Channels
public import CatLib.FusionCategory.FusionMultiplicity.LineDuality
public import CatLib.FusionCategory.FusionMultiplicity.Numbering
public import CatLib.FusionCategory.FusionMultiplicity.Unitary
public import CatLib.Models.GradedHilbert.MarkedTable

/-! # Fusion and unitary realizations of the near-group rules of order four

We evaluate the integral recoupling tables, use the two nonzero vacuum
coefficients for rigidity and equip every trivalent basis with its
orthonormal metric. The graded Hilbert realization carries the same
numbering via the induced tensor equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour.Certificate
open CategoryTheory FusionMultiplicity
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

variable {s : Shape} {R : Type} [Zero R] [Add R] {A : Arithmetic R}
    {value : R → ℂ} {den : ℂ} (h : Certificate s A value den)

def recoupling : (rules s).Recoupling ℂ :=
  h.evaluation.recoupling (channels s) rfl h.rows h.columns h.pentagon h.triangle

theorem vacuum_ne (a : Label) :
    h.recoupling.F a (dual s a) a a (rules s).vacuum (rules s).vacuum ≠ 0 := by
  change (channels s).supported ((A.symbols s).F value den) a (dual s a) a a (0,0,0) (0,0,0) ≠ 0
  rw [h.evaluation.forward,(h.vacuum a).1]
  apply div_ne_zero _ h.evaluation.ne
  split
  · exact h.invDim_ne
  · exact h.evaluation.scale.trans_ne h.evaluation.ne

theorem vacuum_eq (a : Label) :
    h.recoupling.G (dual s a) a (dual s a) (dual s a) (rules s).vacuum (rules s).vacuum =
      h.recoupling.F a (dual s a) a a (rules s).vacuum (rules s).vacuum := by
  change (channels s).supported ((A.symbols s).G value den)
      (dual s a) a (dual s a) (dual s a) (0,0,0) (0,0,0) =
    (channels s).supported ((A.symbols s).F value den) a (dual s a) a a (0,0,0) (0,0,0)
  rw [h.evaluation.forward,h.evaluation.inverse,(h.vacuum a).2]

abbrev Space := h.recoupling.Space

instance : RigidCategory h.Space :=
  h.recoupling.rigidOfDualLabels (dual s) (involutive s) fun a =>
    h.recoupling.exactPairingOfVacuum a (dual s a) (vacuum_unique s a)
      (h.vacuum_ne a) (h.vacuum_eq a)

instance fusion : FusionCategory ℂ h.Space := FusionCategory.ofExisting ℂ h.Space

def labels := h.recoupling.numbering (Equiv.refl Label)

theorem table : categoryTable ℂ h.labels = RankFive.table (row s) := by
  funext a b c
  rw [labels,h.recoupling.categoryTable_numbering]
  exact ((channels s).slots_card a b c).trans (catalog s a b c)

def realization : FusionTable.Realization.{1,0} ℂ (RankFive.table_laws (row s)) :=
  .ofTable ℂ _ h.Space _ h.table

theorem adjoint (a b c d : Label) (p q : Path Label (Fin 4)) :
    star (h.recoupling.F a b c d p q) = h.recoupling.G a b c d p q := by
  change star ((channels s).supported ((A.symbols s).F value den) a b c d p q) =
    (channels s).supported ((A.symbols s).G value den) a b c d p q
  rw [h.evaluation.forward,h.evaluation.inverse]
  unfold VariableSlots.supported
  split <;> simp [h.star_value,h.star_den,Arithmetic.symbols,h.evaluation.zero]

def unitaryModel : GradedHilbert.UnitaryModel h.Space :=
  Hilbert.ofWeightedRecoupling (fun _ _ _ => 1) h.recoupling
    (fun _ => rfl) (fun _ => rfl)
    (fun a b c d p q => by simpa [Hilbert.pathRatio] using h.adjoint a b c d p q)

def unitaryRealization : FusionTable.Realization.{1,0} ℂ (RankFive.table_laws (row s)) :=
  (RankFive.table_laws (row s)).unitaryRealization h.realization.identification h.unitaryModel

end CatLib.NearGroupFour.Certificate
