/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:20:42 +08:00
-/
module

import CatLib.Classification.RankFive.AdjointEightClasses

/-! # The nonintegral degenerate rank-five case -/

open CatLib CategoryTheory MonoidalCategory FusionCenter FusionTable TensorCategory
open CatLib.RankFive CatLib.RankFive.AdjointEight

example {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (e : Fin 5 ≃ SimpleClass C) (h : categoryTable ℂ e = table .adjointSU2Level8)
    (r : RibbonStructure C) :
    IsPrimitiveRoot (twistScalar ℂ r (e 2)) 5 ∧
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsRibbonEquivalent ℂ r.θ (model σ.toRingEquiv).ribbon.θ :=
  ⟨primitive h r,ribbon_model h r⟩

example {z : ℂ} (hz : IsPrimitiveRoot z 5) :
    ∃! q : Quotient braidedRel, (AdjointEight.braided_classification.classesEquiv q).val = z :=
  (AdjointEight.braided_classification.existsUnique_class_iff z).mp hz

example : Nat.card (Quotient braidedRel) = 4 ∧ Nat.card (Quotient ribbonRel) = 4 :=
  ⟨card_braided,card_ribbon⟩

#print axioms CatLib.Fibonacci.SquareFactors.iso_of_fixed
#print axioms CatLib.Fibonacci.SquareFactors.compare_exchange
#print axioms CatLib.RankFive.AdjointEight.ribbon_iff
#print axioms CatLib.RankFive.AdjointEight.ribbon_model
#print axioms CatLib.RankFive.AdjointEight.card_braided
#print axioms CatLib.RankFive.AdjointEight.card_ribbon
