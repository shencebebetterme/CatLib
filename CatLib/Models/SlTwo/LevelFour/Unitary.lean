/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:30:49 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.ParityUnitary
public import CatLib.Models.SlTwo.LevelFour.Recognition
public import CatLib.Models.SlTwo.UnitaryCatalog
public import CatLib.Models.GradedHilbert.MarkedTable

/-! # A unitary level-four model with positive self-duality loop

The standard SU(2) recoupling gives the loop `-√3`. Twisting by the
parity three-cocycle reverses the loop while preserving the real
orthogonal gauge. The numbered table therefore has explicit unitary
realizations at both choices of loop.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.LevelFour.Positive
open CategoryTheory MonoidalCategory FusionChannels FusionCenter GradedHilbert
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 370000

def parity (a : Weight 4) : Multiplicative (ZMod 2) := Multiplicative.ofAdd a.val

theorem parity_mul (a b c : Weight 4) (h : (channels 4).allows a b c) :
    parity c = parity a * parity b := by
  revert a b c
  decide +kernel

def signed : (channels 4).Recoupling ℂ :=
  (SU2.data 4).recoupling.parityTwist parity rfl parity_mul

theorem vacuum_ne (a : Weight 4) : signed.F a a a a 0 0 ≠ 0 :=
  (SU2.data 4).recoupling.parityTwist_vacuum_ne parity rfl parity_mul a
    ((SU2.data 4).vacuum_ne_zero a)

abbrev Space := signed.Space

instance : RigidCategory Space :=
  signed.rigid (fun a => (allows_vacuum 4 a a).mpr rfl) vacuum_ne
instance : FusionCategory ℂ Space := FusionCategory.ofExisting ℂ Space

abbrev line (a : Weight 4) : Space := GradedVec.line ℂ a
instance (a : Weight 4) : Simple (line a) := GradedVec.simple_line ℂ a

def labels : Weight 4 ≃ SimpleClass Space := GradedVec.simpleClassEquiv ℂ

theorem table_eq : categoryTable ℂ labels = table 4 :=
  (recoupling_categoryTable signed (Equiv.refl (Weight 4))).trans
    ((recoupling_categoryTable (SU2.data 4).recoupling (Equiv.refl (Weight 4))).symm.trans
      (SU2.data 4).categoryTable_eq)

def unitaryModel : UnitaryModel Space :=
  ofRealRecoupling signed ((SU2.data 4).recoupling.parityTwist_real parity rfl parity_mul
    (racahF_real 4))

def realization : FusionTable.Realization.{1,0} ℂ (RankFive.table_laws .su2Level4) :=
  .ofTable ℂ _ Space labels (table_eq.trans levelFour_table.symm)

def unitaryRealization : FusionTable.UnitaryRealization.{1,0} (RankFive.table_laws .su2Level4) :=
  (RankFive.table_laws .su2Level4).unitaryRealization realization.identification unitaryModel

theorem loop_eq_sqrt : loop labels table_eq = (Real.sqrt 3 : ℂ) := by
  let p := signed.linePairing 1 ((allows_vacuum 4 1 1).mpr rfl) (vacuum_ne 1)
  rw [loop_eq labels table_eq (SimpleClass.repOfIso (line 1)).symm p, pairingTrace_eq_iff]
  have old := (SU2.data 4).spinHalf_loop (by decide)
  change _ = -(fusionFPDim ℂ ((SU2.data 4).line 1) : ℂ) • 𝟙 _ at old
  rw [(SU2.data 4).line_fpDim,SU2.Four.fundamental] at old
  change (channels 4).lineCup 1 ((SU2.data 4).F 1 1 1 1 0 0)⁻¹ ≫ (channels 4).lineCap 1 =
    -(Real.sqrt 3 : ℂ) • 𝟙 ((channels 4).tensorUnit ℂ) at old
  have e := (SU2.data 4).recoupling.parityTwist_pairing parity rfl parity_mul 1 rfl
  change (channels 4).lineCup 1 (signed.F 1 1 1 1 0 0)⁻¹ ≫ (channels 4).lineCap 1 =
    (Real.sqrt 3 : ℂ) • 𝟙 ((channels 4).tensorUnit ℂ)
  exact e.trans ((congrArg Neg.neg old).trans (by rw [neg_smul,neg_neg]))

end CatLib.SlTwo.LevelFour.Positive
