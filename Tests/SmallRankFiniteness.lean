/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:31:43 +08:00
-/
import CatLib.FusionCategory.Finiteness.SmallRankOver

/-! # Rank-finiteness without weak integrality -/

open CategoryTheory CatLib
universe u v

example {C : Type*} [Category* C] [FusionCategory ℂ C] (h : Nat.card (SimpleClass C) = 2)
    (a b c : SimpleClass C) : fusionMultiplicity ℂ a.rep b.rep c.rep ≤ 1 :=
  fusionMultiplicity_le_one_of_rank_le_two h.le a b c

example {I : Type*} {C : I → Type u} [∀ i, Category.{0} (C i)] [∀ i, FusionCategory ℂ (C i)]
    (h : ∀ i, Nat.card (SimpleClass (C i)) ≤ 3) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, ∃ E : C j ≌ C i,
      E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal :=
  finite_tensor_family_of_rank_le_three C h

example {n : ℕ} (hn : n ≤ 2) : Finite (Quotient (ModularRankModel.ribbonSetoid.{u} n)) :=
  ModularRankModel.finite_of_rank_le_three (hn.trans (by decide))

example : Finite (Quotient (ModularRankModel.ribbonSetoid.{u} 3)) :=
  ModularRankModel.finite_of_rank_le_three le_rfl

#print axioms FusionTable.globalFPDim_le_of_coeff_bound
#print axioms fusionGlobalFPDim_le_of_rank_and_multiplicity
#print axioms finite_tensor_family_of_bounded_rank_and_multiplicity
#print axioms finite_ribbon_quotient_iff_bounded_rank_and_multiplicity
#print axioms fusionMultiplicity_le_one_of_rank_le_two
#print axioms fusionGlobalFPDim_le_of_rank_le_three
#print axioms finite_tensor_family_of_rank_le_three
#print axioms finite_ribbon_quotient_of_rank_le_three
#print axioms ModularRankModel.finite_of_rank_le_three

-- Both low-rank statements use the same bound, even for mixed ranks.
example (r : ℕ) (hr : r ≤ 3) :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, FusionCategory ℂ (C i)], (∀ i, Nat.card (SimpleClass (C i)) = r) →
      ∃ i j, i ≠ j ∧ ∃ E : C i ≌ C j, E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨N, h⟩ := exists_tensor_bound_of_rank_le_three.{u,v} ℂ
  exact ⟨N, fun C _ _ hC => h C fun i => (hC i).trans_le hr⟩

#print axioms exists_complex_dimensions
#print axioms exists_tensor_bound_of_dimension
#print axioms fusionGlobalFPDim_le_of_rank_le_three_over
#print axioms exists_tensor_bound_of_rank_le_three

-- The uniform ribbon bound recovers modular rank finiteness.
example (n : ℕ) :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, BraidedFusionCategory ℂ (C i)]
      (r : ∀ i, RibbonStructure (C i)), (∀ i, (r i).IsModular ℂ) →
      (∀ i, Nat.card (SimpleClass (C i)) = n) →
      ∃ i j, i ≠ j ∧ RibbonStructure.EquivalentOver ℂ (r i) (r j) := by
  obtain ⟨N,h⟩ := exists_ribbon_bound_of_rank_le.{u,v} ℂ n
  exact ⟨N, fun C _ _ r _ hr => h C r fun i => (hr i).le⟩

#print axioms exists_ribbon_bound_of_rank_le
