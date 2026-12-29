/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:22:30 +08:00
-/
module

public import CatLib.Classification.Pointed.Choices
public import CatLib.Classification.Pointed.Rank
public import CatLib.Classification.Pointed.ModularRealizations

/-! # Degenerate rows, actual choices and tensor classes of pointed models -/

@[expose] public section
noncomputable section
open CategoryTheory CatLib CatLib.LowRankPointed CatLib.TensorCategory
set_option backward.isDefEq.respectTransparency false
universe u v

example {C : Type u} [Category.{v} C] [PointedFusionCategory ℂ C] [BraidedCategory C]
    (hr : Nat.card (SimpleClass C) = 3) :
    ∃! a : BraidedLabel, Nonempty (LinearBraidedEquivalence ℂ a.Model C) :=
  all_braided_classification C (by omega) (by omega)

example {C : Type u} [Category.{v} C] [PointedFusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) (hr : Nat.card (SimpleClass C) = 4) :
    ∃! a : SignedLabel, RibbonStructure.EquivalentOver ℂ a.ribbon r :=
  all_ribbon_classification C r (by omega) (by omega)

example : allCounts 4 = (18,46) := exact_all_counts.2.2.1

example : Shape.kleinFour.modularCounts = (5,15) :=
  Shape.exact_modular_counts.2.2.2.1

example : IsTensorEquivalent ℂ (Shape.kleinFour.BraidedModel 3)
    (TensorLabel.Model ⟨.kleinFour,2⟩) :=
  Shape.kleinFour.forget_model 3

example :
    let P := TensorLabel.realization ⟨.kleinFour,2⟩
    (Nat.card (Quotient P.braidingSetoid),Nat.card (Quotient P.ribbonChoiceSetoid)) = (6,20) :=
  Shape.kleinFour.model_choice_counts 2

/-- A nontrivial cyclic class of odd order does not even admit a braiding. -/
example : IsEmpty (BraidedCategory (TensorLabel.Model ⟨.cyclicThree,1⟩)) := by
  let a : TensorLabel := ⟨.cyclicThree,1⟩
  have h := ((Shape.cyclicThree.tensor_realization a.realization).choose_spec.2 1
    ((a.tensor_iff_eq a).mpr rfl)).symm
  refine ⟨fun b => ?_⟩
  obtain ⟨i,hi⟩ := Shape.cyclicThree.braidings a.realization (Quotient.mk _ b)
  have ne : ∀ j, Shape.cyclicThree.forgetIndex j ≠ 1 := by decide +kernel
  exact ne i (hi.trans h)

#print axioms CatLib.LowRankPointed.all_braided_classification
#print axioms CatLib.LowRankPointed.all_ribbon_classification
#print axioms CatLib.LowRankPointed.exact_all_counts
#print axioms CatLib.LowRankPointed.Shape.exact_modular_counts
#print axioms CatLib.LowRankPointed.Shape.exact_realization_counts
#print axioms CatLib.LowRankPointed.Shape.forget_model
#print axioms CatLib.LowRankPointed.Shape.exact_choice_counts
#print axioms CatLib.LowRankPointed.Shape.card_ribbons
