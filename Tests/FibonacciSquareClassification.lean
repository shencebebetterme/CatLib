/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:00:35 +08:00
-/
import CatLib.Classification.RankFour.FibonacciSquareBraidings
import CatLib.Classification.RankFour.FibonacciSquareForget
import CatLib.Models.RankFour.FibonacciProductEquivalence

/-! Tensor, braided and ribbon classifications with no initial positivity hypothesis. -/

open CategoryTheory CatLib CatLib.Fibonacci RankFour
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (h : Model.fibonacciSquared.Represents C)

include h

example : ∃! p : Sym2 Bool, TensorCategory.IsTensorEquivalent ℂ C (Square.basic p).C :=
  Square.unique_tensor_form h

example : IsPseudoUnitary C ↔ TensorCategory.IsTensorEquivalent ℂ C FibonacciProduct.Category :=
  FibonacciProduct.pseudoUnitary_iff h

example : Nat.card (BraidedCategory C) = 4 ∧ Nat.card (RibbonChoices C) = 4 := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨P⟩ := SquareFactors.of_model h
  exact ⟨P.card_braidings,P.card_ribbonChoices⟩

variable [BraidedCategory C]

example : ∃! p : Sym2 (Bool × Bool), TensorCategory.IsBraidedEquivalent ℂ C (Square.oriented p).C :=
  Square.unique_braided_form h

example (r : RibbonStructure C) :
    ∃! p : Sym2 (Bool × Bool), TensorCategory.IsRibbonEquivalent ℂ r.θ (Square.oriented p).ribbon.θ :=
  Square.unique_ribbon_form h r

example (r : RibbonStructure C) : r.IsModular ℂ := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨P⟩ := SquareFactors.of_model h
  exact P.modular r

end

example : Nat.card (Quotient Square.tensorRel) = 3 := Square.card_tensor
example : Nat.card (Quotient Square.braidedRel) = 10 := Square.card_braided
example : Nat.card (Quotient Square.ribbonRel) = 10 := Square.card_ribbon

example (q : Quotient Square.tensorRel) :
    Nat.card {b : Quotient Square.braidedRel // Square.forgetBraiding b = q} =
      if (Square.tensorClasses q).IsDiag then 3 else 4 := Square.card_braided_fiber q

example : TensorCategory.IsRibbonEquivalent ℂ
    (Square.product standardModel yangLeeModel).ribbon.θ (Square.product yangLeeModel standardModel).ribbon.θ := by
  rw [← FusionTable.RibbonRealization.ribbonSetoid_iff,Square.ribbon_classification.equiv_iff,
    Square.product_twists,Square.product_twists]
  exact Sym2.eq_swap

example : TensorCategory.IsRibbonEquivalent ℂ FibonacciProduct.ribbon.θ
    (Square.product standardModel standardModel).ribbon.θ := FibonacciProduct.ribbon_equivalence

#print axioms CatLib.ClosedSimpleClasses.ExactFactorization.fibonacci_equivalence
#print axioms CatLib.Fibonacci.Square.unique_tensor_form
#print axioms CatLib.Fibonacci.Square.unique_braided_form
#print axioms CatLib.Fibonacci.Square.unique_ribbon_form
#print axioms CatLib.Fibonacci.Square.card_braided_fiber
#print axioms CatLib.Fibonacci.SquareFactors.card_braidings
#print axioms CatLib.Fibonacci.SquareFactors.third_twist_eq_one_iff_reverse
#print axioms CatLib.RankFour.FibonacciProduct.ribbon_equivalence
