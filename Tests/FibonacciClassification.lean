/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:03:16 +08:00
-/
import CatLib.Classification.RankTwo.FibonacciRepresentatives
import CatLib.Models.SlTwo.FibonacciEquivalence
import CatLib.Models.WZW.F4LevelOne

/-! The rank-two classification without positivity or a prescribed pivotal structure. -/

open CategoryTheory CatLib CatLib.Fibonacci
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (h : Nat.card (SimpleClass C) = 2) (np : ¬ IsPointedTensorCategory (C := C))

include h np

example : ∃! b : Bool, TensorCategory.IsTensorEquivalent ℂ C (basicModel b).C :=
  unique_tensor_form h np

example : Nat.card (BraidedCategory C) = 2 ∧ Nat.card (RibbonChoices C) = 2 :=
  fixed_structures h np

variable [BraidedCategory C]

example : ∃! p : Bool × Bool,
    TensorCategory.IsBraidedEquivalent ℂ C (orientedModel p.1 p.2).C :=
  unique_braided_form h np

example (r : RibbonStructure C) : ∃! p : Bool × Bool,
    TensorCategory.IsRibbonEquivalent ℂ r.θ (orientedModel p.1 p.2).ribbon.θ :=
  unique_ribbon_form h np r

example (r : RibbonStructure C) : r.IsModular ℂ := by
  obtain ⟨N⟩ := (RankTwo.nonpointed_iff_fibonacci h).mp np
  exact N.modular r

end

example : Nat.card (Quotient tensorRel) = 2 := card_tensor
example : Nat.card (Quotient braidedRel) = 4 := card_braided
example : Nat.card (Quotient ribbonRel) = 4 := card_ribbon
example (q : Quotient tensorRel) :
    Nat.card {b : Quotient braidedRel // forgetBraiding b = q} = 2 := card_braided_fiber q

example : ribbonInvariant yangLeeModel = Complex.exp (2 * Real.pi * Complex.I / 5) :=
  yangLeeModel_twist

example : ¬ TensorCategory.IsTensorEquivalent ℂ Fibonacci.Category yangLeeModel.C :=
  yangLee_distinct

example : TensorCategory.IsRibbonEquivalent ℂ (Transitive.evenRibbon 3).θ Fibonacci.ribbon.θ :=
  SlTwo.SU2.even_three_ribbon

example : ¬ TensorCategory.IsBraidedEquivalent ℂ WZW.G2LevelOne.Category WZW.F4LevelOne.Category :=
  not_braided_reverse standard.rank not_pointed

#print axioms CatLib.Fibonacci.unique_tensor_form
#print axioms CatLib.Fibonacci.unique_braided_form
#print axioms CatLib.Fibonacci.unique_ribbon_form
#print axioms CatLib.Fibonacci.fixed_structures
#print axioms CatLib.Fibonacci.card_braided_fiber
#print axioms CatLib.SlTwo.SU2.even_three_ribbon
