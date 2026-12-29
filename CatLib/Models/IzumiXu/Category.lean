/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:47:54 +08:00
-/
module

public import CatLib.Models.IzumiXu.Channels
public import CatLib.Models.IzumiXu.Inverses
public import CatLib.Models.IzumiXu.Pentagon
public import CatLib.FusionCategory.FusionMultiplicity.LineDuality
public import CatLib.FusionCategory.FusionMultiplicity.Numbering
public import CatLib.FusionCategory.Grothendieck.TableDimension

/-! # Two near-group fusion categories on C₃ -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu
open CategoryTheory FusionMultiplicity

variable (s : Branch)

def recoupling : (rules s).Recoupling ℂ :=
  (evaluation s).recoupling (channels s) rfl (rows s) (columns s) (pentagon s) (triangle s)

theorem vacuum (a : Label) :
    (recoupling s).F a (dual a) a a (rules s).vacuum (rules s).vacuum =
      if a = 3 then (t s:ℂ)/3 else 1 := by
  change (channels s).supported (F s) a (dual a) a a (0,0,0) (0,0,0) = _
  unfold F
  rw [(evaluation s).forward,(vacuum_num s a).1]
  split
  · norm_num [Coeff.value,Coeff.realPart,Coeff.ground]; ring
  · norm_num

theorem vacuum_ne (a : Label) :
    (recoupling s).F a (dual a) a a (rules s).vacuum (rules s).vacuum ≠ 0 := by
  rw [vacuum]
  split
  · exact div_ne_zero (by exact_mod_cast (t_pos s).ne') (by norm_num)
  · exact one_ne_zero

theorem vacuum_eq (a : Label) : (recoupling s).G (dual a) a (dual a) (dual a)
    (rules s).vacuum (rules s).vacuum =
      (recoupling s).F a (dual a) a a (rules s).vacuum (rules s).vacuum := by
  change (channels s).supported (G s) (dual a) a (dual a) (dual a) (0,0,0) (0,0,0) =
    (channels s).supported (F s) a (dual a) a a (0,0,0) (0,0,0)
  unfold F G
  rw [(evaluation s).forward,(evaluation s).inverse,(vacuum_num s a).2]

abbrev Category := (recoupling s).Space

instance : RigidCategory (Category s) :=
  (recoupling s).rigidOfDualLabels dual involutive fun a =>
    (recoupling s).exactPairingOfVacuum a (dual a) (vacuum_unique s a)
      (vacuum_ne s a) (vacuum_eq s a)

instance fusionStructure : FusionCategory ℂ (Category s) :=
  FusionCategory.ofExisting ℂ (Category s)

def labels := (recoupling s).numbering (Equiv.refl Label)

theorem table (a b c : Label) : categoryTable ℂ (labels s) a b c = rule s a b c := by
  rw [labels,(recoupling s).categoryTable_numbering]
  exact (channels s).slots_card a b c

def dimension (i : Label) : ℝ := if i = 3 then s.mult + t s else 1

theorem character : (categoryTable ℂ (labels s)).DimensionCharacter (dimension s) := by
  constructor
  · intro i; have := t_pos s; unfold dimension; split <;> positivity
  · intro i j
    simp_rw [table]
    fin_cases i <;> fin_cases j <;> norm_num [dimension,Fin.sum_univ_four,rule]
    nlinarith [t_square s]

theorem fp (i : Label) : fusionFPDim ℂ (labels s i).rep = dimension s i :=
  (categoryTable_fpDim ℂ (labels s) i).symm.trans ((character s).fpDim_eq i)

end CatLib.IzumiXu
