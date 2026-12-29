/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:54:50 +08:00
-/
import CatLib.Classification.RankFour.FibonacciTimesC2Choices
import CatLib.FusionCategory.Fibonacci.PointedTwists

/-! # Decomposition and classification of the Fibonacci times C₂ rule -/

open CatLib CategoryTheory CatLib.FusionCenter CatLib.FusionTable CatLib.RankFour CatLib.RankFour.FibonacciTimesC2
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (P : Fibonacci.PointedFactors C) (r : RibbonStructure C)

example : IsPrimitiveRoot (twistScalar ℂ r (P.index 3)) 5 :=
  P.twist_fibonacci r

example : twistScalar ℂ r (P.index 2) =
    twistScalar ℂ r (P.index 3) * twistScalar ℂ r (P.index 1) :=
  P.twist_mixed r

example (hm : r.IsModular ℂ) :
    twistScalar ℂ r (P.index 1) ^ 2 = -1 ∧
      ∀ i : Fin 4, i ≠ 0 → twistScalar ℂ r (P.index i) ^ 2 ≠ 1 :=
  ⟨P.twist_pointed r hm,P.twist_sq_ne_one r hm⟩
end

section
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [FusionCategory ℂ C]
    [FusionCategory ℂ D] [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (P : Fibonacci.PointedFactors C) (Q : Fibonacci.PointedFactors D)

example : TensorCategory.IsTensorEquivalent ℂ C D ↔
    ∀ a, TensorCategory.IsTensorEquivalent ℂ (P.factor a).Category (Q.factor a).Category :=
  P.tensor_iff Q

variable [BraidedCategory C] [BraidedCategory D]
example : TensorCategory.IsBraidedEquivalent ℂ C D ↔
    ∀ a, TensorCategory.IsBraidedEquivalent ℂ (P.factor a).Category (Q.factor a).Category :=
  P.braided_iff Q

example (r : RibbonStructure C) (s : RibbonStructure D) :
    RibbonStructure.EquivalentOver ℂ r s ↔
      ∀ a, RibbonStructure.EquivalentOver ℂ (r.pullback (P.factor a).property.ι)
        (s.pullback (Q.factor a).property.ι) :=
  P.ribbon_iff Q r s
end

example : Nat.card TensorClass = 4 ∧ Nat.card BraidedClass = 16 ∧ Nat.card RibbonClass = 32 :=
  ⟨card_tensor,card_braided,card_ribbon⟩

example : Nat.card NondegenerateClass = 8 ∧ Nat.card ModularClass = 16 :=
  ⟨fibonacciTimesC2_nondegenerate_count,fibonacciTimesC2_modular_count⟩

example (M : TensorModel) :
    Nat.card (Quotient M.braidingSetoid) = 4 ∧ Nat.card (Quotient M.ribbonChoiceSetoid) = 8 :=
  ⟨card_braidings M,card_ribbon_choices M⟩

example (M : BraidedModel) :
    Nonempty (RibbonStructure M.C) ∧ Nat.card (Quotient M.ribbonChoiceSetoid) = 2 :=
  ⟨admits_ribbon M,card_ribbons M⟩

example (q : NondegenerateClass) :
    Nat.card {r : ModularClass //
      RibbonRealization.forgetModularRibbon Model.fibonacciTimesC2.table_laws r = q} = 2 :=
  card_modular_fiber q

example (M : TensorModel) :
    (∃ c : RibbonChoices M.C, (M.withRibbon c).ribbon.IsModular ℂ) ↔
      (tensorParameters (Quotient.mk _ M)).2 = 1 :=
  admits_modular_iff M

#print axioms CatLib.Fibonacci.PointedFactors.twist_sq_ne_one
#print axioms CatLib.Fibonacci.PointedFactors.tensor_iff
#print axioms CatLib.Fibonacci.PointedFactors.braided_iff
#print axioms CatLib.Fibonacci.PointedFactors.ribbon_iff
#print axioms CatLib.RankFour.fibonacciTimesC2_nondegenerate_count
#print axioms CatLib.RankFour.fibonacciTimesC2_modular_count
#print axioms CatLib.RankFour.FibonacciTimesC2.card_modular_fiber
#print axioms CatLib.RankFour.FibonacciTimesC2.admits_modular_iff
