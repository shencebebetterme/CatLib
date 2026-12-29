/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:33:55 +08:00
-/
import CatLib.Classification.RankFive.RepD14.Recognition

/-! # Dihedral associators, their relabelling and the obstructed tensor classes -/

open CategoryTheory CatLib CatLib.TensorCategory CatLib.FusionTable
open CatLib.RankFive.RepD14
open CatLib.RepD14 (TensorModel Root Marking tensorMarking)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section
variable {C D : Type*} [CategoryTheory.Category C] [FusionCategory ℂ C]
    [CategoryTheory.Category D] [FusionCategory ℂ D] (P : Marking C) (Q : Marking D)

example : ∃! z : Root, P.BasedEquivalent (tensorMarking z) := P.existsUnique_based

example : IsTensorEquivalent ℂ C D ↔ P.BasedEquivalent Q ∨
    P.BasedEquivalent Q.counter ∨ P.BasedEquivalent Q.rotated :=
  P.tensor_iff_based Q

example : Nonempty (BraidedCategory C) ↔ IsTensorEquivalent ℂ C (FDRep ℂ (DihedralGroup 7)) :=
  P.braidable_iff.trans P.ordinary_iff.symm

example : Nat.card (BraidedCategory C) = if (P.parameter : ℂ) = 1 then 7 else 0 :=
  P.card_braidings

example : Nat.card (RibbonChoices C) = if (P.parameter : ℂ) = 1 then 7 else 0 :=
  P.card_ribbonChoices

variable [BraidedCategory C] [BraidedCategory D]

example : IsBraidedEquivalent ℂ C D ↔ P.braidedIndex = Q.braidedIndex :=
  P.braided_iff Q

example (r : RibbonStructure C) (s : RibbonStructure D) :
    IsRibbonEquivalent ℂ r.θ s.θ ↔ P.braidedIndex = Q.braidedIndex :=
  P.ribbon_iff Q r s

end

example (z w : Root) : IsTensorEquivalent ℂ (TensorModel z) (TensorModel w) ↔
    (z : ℂ) = w ∨ (z : ℂ) = (w : ℂ) ^ 2 ∨ (z : ℂ) = (w : ℂ) ^ 4 := CatLib.RepD14.tensor_iff z w

example : Nat.card {y : MarkedClass // Realization.forgetMarking ℂ laws y = ordinary} = 1 := by
  rw [card_marked_fiber,ite_eq_left rfl]

example : Nat.card MarkedClass  = 7 ∧ Nat.card TensorClass = 3 ∧
    Nat.card BraidedClass = 3 ∧ Nat.card RibbonClass = 3 := ⟨card_marked,card_classes⟩

example : Nat.card {x : TensorClass // ¬ ∃ y : BraidedClass,
    BraidedRealization.forgetBraiding ℂ laws y = x} = 2 := card_nonbraidable

example : ¬ Nonempty (BraidedCategory (tensorRepresentative 1).C) ∧
    ¬ Nonempty (BraidedCategory (tensorRepresentative 2).C) := by
  rw [representative_braidable_iff,representative_braidable_iff]
  decide

example : Nat.card (BraidedCategory (FDRep ℂ (DihedralGroup 7)))  = 7 := by
  have h := Marking.card_braidings RankFive.IntegralRule.repD14.ribbon.identification
  rw [Marking.untwisted RankFive.IntegralRule.repD14.ribbon.identification,ite_eq_left rfl] at h
  exact h

example (x : TensorClass) (h : x ≠ ordinary) :
    Nat.card {y : MarkedClass // Realization.forgetMarking ℂ laws y = x} = 3 := by
  rw [card_marked_fiber,ite_eq_right h]

#print axioms CatLib.RepD14.Marking.marked_braided_iff
#print axioms CatLib.RepD14.Marking.ribbon_iff_twist
#print axioms CatLib.RepD14.Symbols.coherent
#print axioms CatLib.RepD14.Symbols.normalForm
#print axioms CatLib.RepD14.Marking.braidable_iff
#print axioms CatLib.RepD14.Marking.card_braidings
#print axioms CatLib.RepD14.Marking.card_ribbonChoices
#print axioms CatLib.RankFive.RepD14.tensor_classification
#print axioms CatLib.RankFive.RepD14.card_nonbraidable
