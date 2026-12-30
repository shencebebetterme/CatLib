/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:20:42 +08:00
-/
module

import CatLib.Classification.RankFive.AdjointEightBraidings
import CatLib.Classification.RankFive.AdjointEightTensorClasses

/-! # The tensor, braided and ribbon forms of the level-eight adjoint rule -/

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

section
variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]
  (e : Fin 5 ≃ SimpleClass C) (h : categoryTable ℂ e = table .adjointSU2Level8)
  (f : Fin 5 ≃ SimpleClass D) (k : categoryTable ℂ f = table .adjointSU2Level8)
include h

example : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ E : C ≌ (model σ.toRingEquiv).C,
    E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal ∧
      ∀ i, Nonempty (E.functor.obj (e i).rep ≅ ((model σ.toRingEquiv).labels i).rep) :=
  marked_model h

example : Nonempty (BraidedCategory C) ∧ AdmitsSphericalStructure C :=
  ⟨admits_braiding h,AdjointEight.spherical h⟩

example : Nat.card (BraidedCategory C) = 2 ∧ Nat.card (RibbonChoices C) = 2 :=
  ⟨card_braidings h,card_ribbonChoices h⟩

example (b c : BraidedCategory C) : c = b ∨ c = @reverseBraiding C _ _ b :=
  braiding_cases h b c

include k

example : IsTensorEquivalent ℂ C D ↔ globalDim ℂ C = globalDim ℂ D :=
  AdjointEight.tensor_iff h k

example [BraidedCategory C] [BraidedCategory D] (r : RibbonStructure C) (s : RibbonStructure D) :
    IsTensorEquivalent ℂ C D ↔ twistScalar ℂ r (e 2) = twistScalar ℂ s (f 2) ∨
      twistScalar ℂ r (e 2) = (twistScalar ℂ s (f 2))⁻¹ :=
  tensor_iff_twist h k r s

end

example {z : ℂ} :
    (∃! q : Quotient tensorRel, (tensor_classification.classesEquiv q).val = z) ↔
      z = 15 + 5 * (Real.sqrt 5 : ℂ) ∨ z = 15 - 5 * (Real.sqrt 5 : ℂ) :=
  (tensor_classification.existsUnique_class_iff z).symm

example : Nat.card (Quotient tensorRel) = 2 := card_tensor

example (q : Quotient tensorRel) : Nat.card {p : Quotient braidedRel // forgetBraiding p = q} = 2 :=
  card_braided_fiber q

#print axioms CatLib.RankFive.AdjointEight.tensor_form
#print axioms CatLib.RankFive.AdjointEight.marked_model
#print axioms CatLib.RankFive.AdjointEight.admits_braiding
#print axioms CatLib.RankFive.AdjointEight.tensor_iff
#print axioms CatLib.RankFive.AdjointEight.marked_tensor
#print axioms CatLib.RankFive.AdjointEight.card_tensor
#print axioms CatLib.RankFive.AdjointEight.card_braided_fiber
#print axioms CatLib.RankFive.AdjointEight.card_braidings
#print axioms CatLib.RankFive.AdjointEight.card_ribbonChoices
#print axioms CatLib.Fibonacci.SquareFactors.iso_of_fixed
#print axioms CatLib.Fibonacci.SquareFactors.compare_exchange
#print axioms CatLib.RankFive.AdjointEight.ribbon_iff
#print axioms CatLib.RankFive.AdjointEight.ribbon_model
#print axioms CatLib.RankFive.AdjointEight.card_braided
#print axioms CatLib.RankFive.AdjointEight.card_ribbon
