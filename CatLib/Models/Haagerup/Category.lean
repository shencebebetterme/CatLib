/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:22:50 +08:00
-/
module

public import CatLib.Models.Haagerup.Inverse
public import CatLib.FusionCategory.FusionMultiplicity.Numbering

/-! # The complex Haagerup fusion category on six simple lines -/

@[expose] public section
noncomputable section
namespace CatLib.Haagerup
open CategoryTheory FusionMultiplicity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def recoupling : rules.Recoupling ℂ where
  F a b c d x y := F a b c d x.1 y.1
  G a b c d x y := G a b c d x.1 y.1
  supportF a b c d x y h := by
    obtain ⟨i,j,k,l⟩ := support h
    exact ⟨Bool.and_eq_true_iff.mpr ⟨i,j⟩,Bool.and_eq_true_iff.mpr ⟨k,l⟩⟩
  supportG a b c d x y h := by
    obtain ⟨i,j,k,l⟩ := support h
    exact ⟨Bool.and_eq_true_iff.mpr ⟨i,j⟩,Bool.and_eq_true_iff.mpr ⟨k,l⟩⟩
  rows a b c d x y := by
    obtain ⟨x,⟨⟩,⟨⟩⟩ := x
    obtain ⟨y,⟨⟩,⟨⟩⟩ := y
    simpa [FusionMultiplicity.Path,Fintype.sum_prod_type,Rules.leftValid,rules] using (inverse a b c d x y).1
  columns a b c d x y := by
    obtain ⟨x,⟨⟩,⟨⟩⟩ := x
    obtain ⟨y,⟨⟩,⟨⟩⟩ := y
    simpa [FusionMultiplicity.Path,Fintype.sum_prod_type,Rules.rightValid,rules] using (inverse a b c d x y).2
  triangle a b d i h q := by
    obtain ⟨q,⟨⟩,⟨⟩⟩ := q
    simp [rules,F,symbol,num,triangle a b d h]
    split <;> norm_num [Entry.num]
  pentagon a b c d e x p z t _ _ _ _ _ _ := by
    simpa [FusionMultiplicity.Path,Fintype.sum_prod_type] using pentagon a b c d e x p z t

abbrev Category := recoupling.Space

def dual (a : Label) : Label := if a.val < 3 then ⟨(3-a.val)%3, by omega⟩ else a

private theorem vac : ∀ a : Label, entry a (dual a) a a 0 0 =
    (if a.val < 3 then .one else .vacuum) := by decide +kernel

theorem vacuum (i : Bool) (a : Label) : symbol i a (dual a) a a 0 0 =
    if a.val < 3 then 1 else (s:ℂ) := by
  rw [symbol,num,vac]
  split <;> norm_num [Entry.num,Coeff.six,Coeff.value,Coeff.realPart,Coeff.ground]

instance : RigidCategory Category :=
  recoupling.rigidOfDualLabels dual (by unfold Function.Involutive; decide +kernel)
    fun a => recoupling.exactPairingOfVacuum a (dual a)
      (by revert a; decide +kernel)
      (by
        change symbol false a (dual a) a a 0 0 ≠ 0
        rw [vacuum]; split
        · exact one_ne_zero
        · exact_mod_cast s_pos.ne')
      (by
        have inv : ∀ a, dual (dual a) = a := by decide +kernel
        have h : ∀ a : Label, (dual a).val < 3 ↔ a.val < 3 := by decide +kernel
        have e := vacuum true (dual a)
        simp only [inv,h] at e
        exact e.trans (vacuum false a).symm)

def labels := recoupling.numbering (Equiv.refl Label)

theorem table (a b c : Label) :
    categoryTable ℂ labels a b c = if allows a b c then 1 else 0 := by
  rw [labels,recoupling.categoryTable_numbering]
  change Fintype.card { _i : Unit // allows a b c } = _
  split
  · next h => simp [h]
  · next h => simp [h]

end CatLib.Haagerup
