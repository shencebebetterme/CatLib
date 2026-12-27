/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:23:17 +08:00
-/
module

public import CatLib.Classification.Modular.WZW

@[expose] public section

/-! # The low-rank classification and its concrete representatives -/

open CategoryTheory CatLib CatLib.PrimeModularRule
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
universe u v

example {C : Type u} [Category.{v} C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C} (h : r.IsPrimeModular ℂ)
    (lo : 2 ≤ Nat.card (SimpleClass C)) (hi : Nat.card (SimpleClass C) ≤ 5) :
    ∃! a : PrimeModularRule, Nonempty (FusionRulesEquiv ℂ C a.model.C) :=
  h.wzw_classification lo hi

example {C : Type u} [Category.{v} C] [FusionCategory ℂ C] {a b : PrimeModularRule}
    (h : Nonempty (FusionRulesEquiv ℂ C a.model.C))
    (g : Nonempty (FusionRulesEquiv ℂ C b.model.C)) : a = b :=
  a.model.unique b.model h g

example (a : PrimeModularRule) :
    Nat.card (SimpleClass a.model.C) = a.entry.rank := a.model.rank
example (a : PrimeModularRule) :
    letI := BraidedFusionCategory.ofExisting ℂ a.model.C
    a.model.ribbon.IsPrimeModular ℂ := a.model.prime

example : fibonacci.model.C = SlTwo.SU2.EvenPart 3 := rfl
example : cyclicTwo.model.C = SlTwo.SU2 1 := rfl
example : cyclicThree.model.C = WZW.ALevelOne.Category 2 := rfl
example : ising.model.C = SlTwo.SU2 2 := rfl
example : adjointFive.model.C = SlTwo.SU2.EvenPart 5 := rfl
example : cyclicFour.model.C = WZW.ALevelOne.Category 3 := rfl
example : kleinFour.model.C = WZW.W WZW.EvenOrthogonalEight.typeD 1 := rfl
example : adjointSeven.model.C = SlTwo.SU2.EvenPart 7 := rfl
example : cyclicFive.model.C = WZW.ALevelOne.Category 4 := rfl
example : suTwoFour.model.C = SlTwo.SU2 4 := rfl
example : adjointNine.model.C = SlTwo.SU2.EvenPart 9 := rfl
example : adjointThreeFour.model.C = WZW.SpecialLinearThree.integral.Category := rfl

#print axioms CatLib.RibbonStructure.IsPrimeModular.grothendieck_ring_classification
#print axioms CatLib.RibbonStructure.IsPrimeModular.wzw_classification
#print axioms CatLib.PrimeModularRule.Model.unique
#print axioms CatLib.PrimeModularRule.model
#print axioms CatLib.PrimeModularRule.model_pointed
#print axioms CatLib.PrimeModularRule.model_weaklyIntegral
#print axioms CatLib.WZW.SpecialLinearThree.integral_table
#print axioms CatLib.WZW.SpecialLinearThree.integral_prime
#print axioms CatLib.WZW.EvenOrthogonalEight.levelOne
