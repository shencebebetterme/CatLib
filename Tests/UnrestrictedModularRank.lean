/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:53:13 +08:00
-/
import CatLib.FusionCategory.Finiteness.RankFiniteness

/-! # Rank-finiteness with no arithmetic or weak-integrality hypothesis -/

open CategoryTheory CatLib

universe u v w

example (n : ℕ) : Finite (Quotient (ModularRankModel.ribbonSetoid.{u} n)) :=
  ModularRankModel.finite n

example (n : ℕ) : ∃ m : ℕ, ∀ X : ModularRankModel.{u} n,
    IsIntegral ℤ ((rankConductor n : ℂ)^m * X.inverseDimension) :=
  ModularRankModel.uniform_exponent n

example {N : ℕ} {C : Type u} [Category.{v} C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) (hm : r.IsModular ℂ) (hr : Nat.card (SimpleClass C) ≤ N) :
    fusionGlobalFPDim (C := C) ℂ ≤ modularFPDimBound N :=
  modular_globalFPDim_le_of_rank_le r hm hr

variable {N : ℕ} {I : Type w} {C : I → Type u} [∀ i, Category.{0} (C i)]
    [∀ i, FusionCategory ℂ (C i)] [∀ i, BraidedCategory (C i)]
    (r : ∀ i, RibbonStructure (C i)) (hm : ∀ i, (r i).IsModular ℂ)
    (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ N)

include hm hr in
example : ∃ T : Finset I, ∀ i, ∃ j ∈ T, RibbonStructure.EquivalentOver ℂ (r j) (r i) :=
  finite_modular_family_of_rank_le r hm hr

#print axioms CatLib.finite_properUnitSolutions
#print axioms CatLib.rankSolutions_finite
#print axioms CatLib.ModularRankModel.finite
#print axioms CatLib.ModularRankModel.uniform_exponent
#print axioms CatLib.modular_globalFPDim_le_of_rank_le
#print axioms CatLib.finite_modular_dimensions_of_rank_le
#print axioms CatLib.finite_modular_quotient_of_rank_le
#print axioms CatLib.finite_modular_family_of_rank_le
