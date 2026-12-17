/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:48:32 +08:00
-/
import CatLib.FusionCategory.Finiteness.BoundedModularRank

/-! # Bounded rank without numberings or fixed ranks -/

open CategoryTheory CatLib
universe u v w

variable {N : ℕ} (h : ∀ n ≤ N, (rankSolutions n).Finite)

section Dimension
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) (hm : r.IsModular ℂ) (hr : Nat.card (SimpleClass C) ≤ N)

include hm hr in
example : fusionGlobalFPDim (C := C) ℂ ∈ modularFPDimCandidates N :=
  modular_globalFPDim_mem_candidates r hm hr

include h hm hr in
example : fusionGlobalFPDim (C := C) ℂ ≤ modularFPDimBound N :=
  modular_globalFPDim_le_of_bounded_rows r hm hr h
end Dimension

section Family
variable {I : Type w} {C : I → Type u} [∀ i, Category.{0} (C i)]
    [∀ i, FusionCategory ℂ (C i)] [∀ i, BraidedCategory (C i)]
    (r : ∀ i, RibbonStructure (C i)) (hm : ∀ i, (r i).IsModular ℂ)
    (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ N)
include h hm hr

example : (Set.range fun i => fusionGlobalFPDim (C := C i) ℂ).Finite :=
  finite_modular_dimensions_of_bounded_rows r hm hr h

example : Finite (Quotient (RibbonStructure.familySetoid ℂ r)) :=
  finite_modular_quotient_of_bounded_rows r hm hr h

example : ∃ T : Finset I, ∀ i, ∃ j ∈ T, RibbonStructure.EquivalentOver ℂ (r j) (r i) :=
  finite_modular_family_of_bounded_rows r hm hr h
end Family

#print axioms modularFPDimCandidates_finite
#print axioms modular_globalFPDim_mem_candidates
#print axioms modular_globalFPDim_le_of_bounded_rows
#print axioms finite_modular_dimensions_of_bounded_rows
#print axioms finite_modular_quotient_of_bounded_rows
#print axioms finite_modular_family_of_bounded_rows
