/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:17:12 +08:00
-/
import CatLib.Classification.Modular.AdjointSU2

/-! # Structural classification of the odd adjoint rule -/

open CatLib CategoryTheory CatLib.SlTwo CatLib.PrimeModularRule

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {ℓ : ℕ}
    (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ) (e : Fin (ℓ/2+1) ≃ SimpleClass C)
    (h : categoryTable ℂ e = evenTable ℓ)
include odd pos h

example : ¬ IsPointedTensorCategory (C := C) := even_not_pointed odd e h pos

example : ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
    TensorCategory.IsTensorEquivalent ℂ C (SU2.evenModel ℓ σ).C :=
  even_tensor_model odd pos e h

variable [BraidedCategory C]

example : ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
    TensorCategory.IsBraidedEquivalent ℂ C (SU2.evenModel ℓ σ).C :=
  even_braided_model odd pos e h

example : letI := BraidedFusionCategory.ofExisting ℂ C
    ∃! r : RibbonStructure C, r.IsPrimeModular ℂ :=
  even_unique_ribbon odd pos e h

example (r : RibbonStructure C) : ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
    TensorCategory.IsRibbonEquivalent ℂ r.θ (SU2.evenModel ℓ σ).ribbon.θ :=
  even_ribbon_model odd pos e h r
end

example : Nat.card (Quotient (Model.tensorSetoid .adjointFive)) = 3 ∧
    Nat.card (Quotient (Model.braidedSetoid .adjointFive)) = 6 ∧
    Nat.card (Quotient (Model.ribbonSetoid .adjointFive)) = 6 :=
  Model.adjoint_counts adjointFive_even (by decide) (by decide)

example : Nat.card (Quotient (Model.tensorSetoid .adjointSeven)) = 3 ∧
    Nat.card (Quotient (Model.braidedSetoid .adjointSeven)) = 6 ∧
    Nat.card (Quotient (Model.ribbonSetoid .adjointSeven)) = 6 :=
  Model.adjoint_counts adjointSeven_even (by decide) (by decide)

example : Nat.card (Quotient (Model.tensorSetoid .adjointNine)) = 5 ∧
    Nat.card (Quotient (Model.braidedSetoid .adjointNine)) = 10 ∧
    Nat.card (Quotient (Model.ribbonSetoid .adjointNine)) = 10 :=
  Model.adjoint_counts adjointNine_even (by decide) (by decide)

noncomputable example : Quotient (Model.braidedSetoid .adjointSeven) ≃ {z : ℂ // IsPrimitiveRoot z 9} :=
  Model.adjointBraidedParameters adjointSeven_even (by decide) (by decide)

example (P : FusionTable.BraidedRealization.Nondegenerate.{1,0} (entry .adjointNine).laws) :
    Nonempty (RibbonStructure P.val.C) :=
  adjoint_ribbon adjointNine_even (by decide) (by decide) P.val

#print axioms CatLib.SlTwo.even_tensor_model
#print axioms CatLib.SlTwo.even_braided_classes
#print axioms CatLib.SlTwo.even_unique_ribbon
#print axioms CatLib.SlTwo.even_profile
#print axioms CatLib.SlTwo.even_forget_iff
#print axioms CatLib.PrimeModularRule.Model.adjoint_counts
#print axioms CatLib.PrimeModularRule.adjointSeven_counts
#print axioms CatLib.PrimeModularRule.adjointNine_counts
