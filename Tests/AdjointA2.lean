/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:34:55 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointClasses
public import CatLib.Models.WZW.SpecialLinearThree.Adjoint

/-! # Intrinsic data of the adjoint level-four A₂ category -/

@[expose] public section
noncomputable section
open CatLib CategoryTheory MonoidalCategory FusionCenter AdjointThreeFour TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule) (r : RibbonStructure C)

include h

example : IsPrimitiveRoot (twistScalar ℂ r (e 4)) 7 := by
  rw [twist_four h r]
  exact primitive h r

example : ribbonSimpleDimension r (e 3) =
    1 + twistScalar ℂ r (e 4) + (twistScalar ℂ r (e 4))⁻¹ := by
  rw [twist_four h r]
  exact dim h r

example (i : Fin 5) : twistScalar ℂ r (e i) = twistScalar ℂ r (e 3) ^ degree i :=
  (phases h r).2 i

example {D : Type*} [Category* D] [BraidedFusionCategory ℂ D]
    {f : Fin 5 ≃ SimpleClass D} (k : categoryTable ℂ f = rule) (s : RibbonStructure D) :
    IsBraidedEquivalent ℂ C D ↔ twistScalar ℂ r (e 3) = twistScalar ℂ s (f 3) :=
  braided_iff h k r s

example : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsRibbonEquivalent ℂ r.θ (model σ.toRingEquiv).ribbon.θ :=
  ribbon_model h r

end

example : Nat.card (Quotient braidedRel) = 6 ∧ Nat.card (Quotient ribbonRel) = 6 :=
  ⟨card_braided,card_ribbon⟩

#print axioms CatLib.AdjointThreeFour.card_modular
#print axioms CatLib.AdjointThreeFour.tensor_iff_braided_or_reverse

open CatLib.WZW.SpecialLinearThree in
example : IsPrimitiveRoot (twistScalar ℂ integralRibbon (integralLabels 3)) 7 := by
  let := BraidedFusionCategory.ofExisting ℂ Integral
  exact primitive integral_table integralRibbon

#print axioms CatLib.AdjointThreeFour.spectrum
#print axioms CatLib.AdjointThreeFour.quadratic
