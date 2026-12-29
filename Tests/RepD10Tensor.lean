/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:31:56 +08:00
-/
import CatLib.Classification.RankFour.RepD10.Choices

/-! # Dihedral associators, their relabelling and the obstructed tensor classes -/

open CategoryTheory CatLib CatLib.TensorCategory CatLib.FusionTable
open CatLib.RankFour.RepD10
open CatLib.RepD10 (TensorModel Root Marking tensorMarking)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section
variable {C D : Type*} [CategoryTheory.Category C] [FusionCategory ℂ C]
    [CategoryTheory.Category D] [FusionCategory ℂ D] (P : Marking C) (Q : Marking D)

example : ∃! z : Root, P.BasedEquivalent (tensorMarking z) := P.existsUnique_based

example : IsTensorEquivalent ℂ C D ↔ P.BasedEquivalent Q ∨ P.BasedEquivalent Q.exchanged :=
  P.tensor_iff_based Q

example : Nonempty (BraidedCategory C) ↔ IsTensorEquivalent ℂ C Ordinary :=
  P.braidable_iff.trans P.ordinary_iff.symm

example : Nat.card (BraidedCategory C) = if (P.parameter : ℂ) = 1 then 5 else 0 :=
  P.card_braidings

example : Nat.card (RibbonChoices C) = if (P.parameter : ℂ) = 1 then 5 else 0 :=
  P.card_ribbonChoices

end

example (z w : Root) : IsTensorEquivalent ℂ (TensorModel z) (TensorModel w) ↔
    (z : ℂ) = w ∨ (z : ℂ) = (w : ℂ)⁻¹ := CatLib.RepD10.tensor_iff z w

example : Nat.card {y : MarkedClass // Realization.forgetMarking ℂ laws y = ordinary} = 1 := by
  rw [card_marked_fiber,ite_eq_left rfl]

example : Nat.card MarkedClass = 5 ∧ Nat.card TensorClass = 3 ∧
    Nat.card BraidedClass = 3 ∧ Nat.card RibbonClass = 3 := ⟨card_marked,card_classes⟩

example : Nat.card {x : TensorClass // ¬ ∃ y : BraidedClass,
    BraidedRealization.forgetBraiding ℂ laws y = x} = 2 := card_nonbraidable

example : ¬ Nonempty (BraidedCategory (tensorRepresentative 1).C) ∧
    ¬ Nonempty (BraidedCategory (tensorRepresentative 2).C) := by
  rw [representative_braidable_iff,representative_braidable_iff]
  decide

example : Nat.card (BraidedCategory Ordinary) = 5 := by
  have h := Marking.card_braidings RankFour.repD10_ribbon.identification
  rw [Marking.untwisted RankFour.repD10_ribbon.identification,ite_eq_left rfl] at h
  exact h

#print axioms CatLib.RepD10.Symbols.coherent
#print axioms CatLib.RepD10.Symbols.normalForm
#print axioms CatLib.RepD10.Marking.braidable_iff
#print axioms CatLib.RepD10.Marking.card_braidings
#print axioms CatLib.RepD10.Marking.card_ribbonChoices
#print axioms CatLib.RankFour.RepD10.tensor_classification
#print axioms CatLib.RankFour.RepD10.card_nonbraidable
