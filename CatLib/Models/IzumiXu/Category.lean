/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:47:54 +08:00
-/
module

public import CatLib.Models.IzumiXu.Channels
public import CatLib.Models.IzumiXu.Pentagon
public import CatLib.FusionCategory.FusionMultiplicity.LineDuality
public import CatLib.FusionCategory.FusionMultiplicity.Numbering
public import CatLib.FusionCategory.Grothendieck.TableDimension

/-! # The near-group fusion category of type ℤ/3 + 3 -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu
open CategoryTheory FusionMultiplicity

def recoupling : rules.Recoupling ℂ :=
  channels.recoupling F G left_inverse right_inverse pentagon triangle

theorem vacuum (a : Label) :
    recoupling.F a (dual a) a a rules.vacuum rules.vacuum = if a = 3 then (t:ℂ)/3 else 1 := by
  change channels.supported F a (dual a) a a (0,0,0) (0,0,0) = _
  rw [eval_forward,(vacuum_num a).1]
  split
  · norm_num [Coeff.value,Coeff.realPart,Coeff.ground]; ring
  · norm_num

theorem vacuum_ne (a : Label) :
    recoupling.F a (dual a) a a rules.vacuum rules.vacuum ≠ 0 := by
  rw [vacuum]
  split
  · exact div_ne_zero (by exact_mod_cast t_pos.ne') (by norm_num)
  · exact one_ne_zero

theorem vacuum_eq (a : Label) : recoupling.G (dual a) a (dual a) (dual a)
    rules.vacuum rules.vacuum = recoupling.F a (dual a) a a rules.vacuum rules.vacuum := by
  change channels.supported G (dual a) a (dual a) (dual a) (0,0,0) (0,0,0) =
    channels.supported F a (dual a) a a (0,0,0) (0,0,0)
  rw [eval_forward,eval_inverse,(vacuum_num a).2]

theorem vacuum_unique : ∀ a i, rules.allows (dual a) a rules.unit i =
    decide (i = rules.unitSlot) := by decide +kernel

abbrev Category := recoupling.Space

instance : RigidCategory Category :=
  recoupling.rigidOfDualLabels dual involutive fun a =>
    recoupling.exactPairingOfVacuum a (dual a) (vacuum_unique a) (vacuum_ne a) (vacuum_eq a)

instance fusionStructure : FusionCategory ℂ Category := FusionCategory.ofExisting ℂ Category

def labels := recoupling.numbering (Equiv.refl Label)

theorem table (a b c : Label) : categoryTable ℂ labels a b c = multiplicity a b c := by
  rw [labels,recoupling.categoryTable_numbering]
  exact channels.slots_card a b c

def dimension (i : Label) : ℝ := if i = 3 then (3 + Real.sqrt 21)/2 else 1

theorem character : (categoryTable ℂ labels).DimensionCharacter dimension := by
  constructor
  · intro i; unfold dimension; split <;> positivity
  · intro i j
    simp_rw [table]
    fin_cases i <;> fin_cases j <;> norm_num [dimension,Fin.sum_univ_four,multiplicity]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]

theorem fp (i : Label) : fusionFPDim ℂ (labels i).rep = dimension i :=
  (categoryTable_fpDim ℂ labels i).symm.trans (character.fpDim_eq i)

end CatLib.IzumiXu
