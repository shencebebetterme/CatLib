/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:46:44 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Classes
public import CatLib.Classification.SmallRankPerronCounts
public import CatLib.FusionCategory.FusionMultiplicity.Symbols
public import CatLib.FusionCategory.Grothendieck.UnitaryRecognition
public import CatLib.Models.EvenE6.Unitary
public import CatLib.Models.GradedHilbert.MarkedTable

/-! # The two unitary even E₆ tensor classes

The two signs of the imaginary phase at the positive real root give
inequivalent tensor categories. The Hilbert metrics on the vertices
are real, so the same weights work for both solutions. Together they
exhaust the pseudo-unitary fiber of the even E₆ table.
-/

@[expose] public section
noncomputable section
namespace CatLib.EvenE6
open CategoryTheory FusionMultiplicity FusionTable GradedHilbert TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096

namespace Parameter

/-- The second sign of the imaginary phase, leaving the real root unchanged. -/
def conjugateOriginal : Parameter :=
  { original with b := -Complex.I, b_sq := by rw [neg_sq, Complex.I_sq] }

theorem conjugate_data :
    conjugateOriginal.model.data = recoupling.map starRingAut.toRingHom := by
  apply Rules.Recoupling.ext
  intro a b c d
  apply Matrix.ext
  intro p q
  change conjugateOriginal.automorphism (supported F a b c d p q) =
    star (supported F a b c d p q)
  unfold supported
  split
  · simp [F, Coeff.value, conjugateOriginal, original, map_ofNat]
  · simp

def standardHilbert : UnitaryModel original.Space := by
  change UnitaryModel original.model.data.Space
  rw [original_model]
  exact unitaryModel

def conjugateHilbert : UnitaryModel conjugateOriginal.Space := by
  change UnitaryModel conjugateOriginal.model.data.Space
  rw [conjugate_data]
  exact conjugateUnitaryModel

theorem distinct_hilbert :
    ¬ IsTensorEquivalent ℂ standardHilbert.Category conjugateHilbert.Category := by
  intro e
  have h := (equivalent_iff original conjugateOriginal).mp
    (standardHilbert.tensorEquivalent.symm.trans (e.trans conjugateHilbert.tensorEquivalent))
  have w := congrArg (fun a => a.b.im) h
  norm_num [conjugateOriginal, original] at w

end Parameter

open Parameter
local notation "h₃" => RankThree.table_laws RankThree.Model.evenE6

theorem unitary_of_pseudoUnitary (P : Realization ℂ h₃) (p : IsPseudoUnitary P.C) :
    Nonempty (UnitaryModel P.C) :=
  UnitaryRealization.of_perronCount_two
    ((h₃).unitaryRealization original.realization.identification standardHilbert)
    ((h₃).unitaryRealization conjugateOriginal.realization.identification conjugateHilbert)
    distinct_hilbert (RankThree.perronCount_eq .evenE6) P p

end CatLib.EvenE6
