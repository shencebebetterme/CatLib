/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:40:42 +08:00
-/
import CatLib.FusionCategory.Finiteness.BraidedRank

/-! # Rank finiteness without nondegeneracy or a choice of spherical structure -/

open CategoryTheory CatLib
universe u v w

example {C : Type u} [Category.{v} C] [FusionCategory ℂ C] [BraidedCategory C] :
    fusionGlobalFPDim (C := C) ℂ ≤ braidedFPDimBound (Nat.card (SimpleClass C)) :=
  braided_globalFPDim_le_of_rank_le le_rfl

section
variable {I : Type w} (C : I → Type u) [∀ i, Category.{v} (C i)]
  [∀ i, FusionCategory ℂ (C i)] [∀ i, BraidedCategory (C i)]
  (n : ℕ) (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ n)
include hr

example : ∃ s : Finset I, ∀ i, ∃ j ∈ s, Nonempty (LinearBraidedEquivalence ℂ (C j) (C i)) :=
  finite_braided_family_of_rank_le C hr

example (r : ∀ i, RibbonStructure (C i)) :
    Finite (Quotient (RibbonStructure.familySetoid ℂ r)) :=
  finite_ribbon_quotient_of_rank_le r hr

end

example (n : ℕ) : Finite (Quotient (BraidedRankModel.braidedSetoid.{u,v} n)) :=
  BraidedRankModel.finite n

#print axioms FusionCenter.CanonicalCover.rank_twice
#print axioms ClosedSimpleClasses.rank_sup_le
#print axioms ClosedSimpleClasses.rank_le_centralizer_mul_fpDim
#print axioms FusionCenter.rank_center_le_of_braided_spherical
#print axioms finite_braided_dimensions_of_rank_le
#print axioms BraidedRankModel.finite
#print axioms finite_ribbon_family_of_rank_le
