/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:56:32 +08:00
-/
import CatLib.Classification.Modular.WittFibers
import CatLib.Classification.Modular.WittOrbits

/-! # Regression tests for direct low-rank Witt comparison and condensation -/

open CatLib CategoryTheory MonoidalCategory CatLib.LowRankModular CatLib.LowRankPointed
open CatLib.SlTwo CatLib.SlTwo.LevelFour
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

example : Nat.card (Quotient (WittModels.wittSetoid 2)) = 70 ∧
    Nat.card (Quotient (WittModels.wittSetoid 1)) = 70 := witt_counts

example : Nat.card (wittAt 2) = 6 ∧ Nat.card (wittAt 3) = 16 ∧
    Nat.card (wittAt 4) = 30 ∧ Nat.card (wittAt 5) = 20 := witt_counts_by_rank

example : Nat.card WittLabel.Fixed = 4 := WittLabel.card_fixed

example : Nat.card (Quotient (WittModels.unorientedSetoid 2)) = 37 :=
  WittModels.card_unoriented le_rfl

example : Nat.card (Quotient (WittModels.unorientedSetoid 1)) = 37 :=
  WittModels.card_unoriented (by decide)

example : Nat.card (WittFiber 2 0) = 4 := WittFiber.card_vacuum (by decide) le_rfl
example : Nat.card (WittFiber 1 0) = 5 := WittFiber.card_vacuum le_rfl (by decide)

example (i : Fin 2) : Nat.card (WittFiber 2 (Three.value i)) = 3 :=
  WittFiber.card_three (by decide) le_rfl i

example (i : Fin 2) : Nat.card {x // classWitt x = Three.value i} = 2 :=
  card_condensation_fiber i

example (w : WittGroup ℂ) :
    w ∈ wittAt 3 ∧ w ∈ wittAt 5 ↔ ∃ i, Three.value i = w := by
  simp only [common_witt_iff (n := 3) (k := 5) (by decide) (by decide) le_rfl,
    true_and]

example (w : WittGroup ℂ) :
    w ∈ wittAt 1 ∧ w ∈ wittAt 4 ↔ w = 0 := by
  rw [wittAt_one,Set.mem_singleton_iff]
  exact ⟨And.left,fun h => ⟨h,h.symm ▸ (zero_mem_wittAt_iff (by decide) (by decide)).mpr
    (.inr rfl)⟩⟩

example (i : Fin 2) : Three.value i ≠ -Three.value i := Three.value_ne_neg i

example : addOrderOf Label.threeFermion.witt.val = 2 :=
  LowRankPointed.Involution.order ⟨_,.inr rfl⟩

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C} (m : r.IsModular ℂ) (hi : Nat.card (SimpleClass C) ≤ 5)
    {D : Type*} [Category* D] [BraidedFusionCategory ℂ D]
    {s : RibbonStructure D} (n : s.IsModular ℂ) (hd : Nat.card (SimpleClass D) ≤ 5)

include hi hd in
example (h : m.wittClass = n.wittClass) (z : m.wittClass ≠ 0)
    (a : ¬ ∃ i, m.wittClass = Three.value i) :
    Nonempty (LinearBraidedEquivalence ℂ C D) := by
  rcases (m.wittClass_eq_iff_categories hi n hd).mp h with E | ⟨u,_⟩ | ⟨i,u,_⟩
  · exact E
  · exact (z ((m.reducesToVacuum_iff hi).mp u)).elim
  exact (a ⟨i,(m.reducesToThree_iff hi i).mp u⟩).elim

example {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (na : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A))
    {B : D} [MonObj B] (hb : IsConnectedEtaleAlgebraObject ℂ B)
    (nb : ¬ Nonempty (Mon.trivial D ≅ Mon.mk B)) :
    letI := ha.1.1
    letI := hb.1.1
    m.wittLabel hi = n.wittLabel hd ↔
      Nonempty (LinearBraidedEquivalence ℂ (LocalModules A) (LocalModules B)) :=
  (m.wittLabel_eq_iff hi n hd).trans (m.wittClass_eq_iff_local hi ha n hd hb (.inr na) (.inr nb))

example {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (na : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A))
    {B : D} [MonObj B] (hb : IsConnectedEtaleAlgebraObject ℂ B)
    (nb : ¬ Nonempty (Mon.trivial D ≅ Mon.mk B)) :
    letI := ha.1.1
    letI := hb.1.1
    letI := reverseBraiding (LocalModules B)
    m.wittLabel hi = (n.wittLabel hd).reverse ↔
      Nonempty (LinearBraidedEquivalence ℂ (LocalModules A) (LocalModules B)) :=
  (m.wittLabel_eq_reverse_iff hi n hd).trans
    (m.wittClass_eq_neg_iff_local hi ha n hd hb (.inr na) (.inr nb))

variable (e : Weight 4 ≃ SimpleClass C) (h : categoryTable ℂ e = SlTwo.table 4)

example : reductionIndex e h = 0 ↔
    bracket e h ^ 2 = qPhase 4 1 ^ 1 ∨ bracket e h ^ 2 = qPhase 4 1 ^ 7 :=
  reductionIndex_eq_iff e h 0

example : reductionIndex e h = 1 ↔
    bracket e h ^ 2 = qPhase 4 1 ^ 5 ∨ bracket e h ^ 2 = qPhase 4 1 ^ 11 :=
  reductionIndex_eq_iff e h 1

example {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (na : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) (i : Fin 2) :
    letI := ha.1.1
    Nonempty (LinearBraidedEquivalence ℂ (LocalModules A) (Three.label i).Model) ↔
      reductionIndex e h = i := by
  rw [proper_local_iff e h ha na,reductionIndex_fourth,coordinate_injective.eq_iff]

end

#print axioms NondegenerateBraidedFusion.wittClass_eq_iff_direct
#print axioms NondegenerateBraidedFusion.isMax_iff_largest_dimension
#print axioms RibbonStructure.IsModular.direct_reduction
#print axioms RibbonStructure.IsModular.wittClass_eq_iff_categories
#print axioms RibbonStructure.IsModular.wittClass_eq_neg_iff_categories
#print axioms RibbonStructure.IsModular.wittClass_self_inverse_iff
#print axioms SlTwo.LevelFour.proper_local_iff
#print axioms SlTwo.LevelFour.witt_inverse_iff
#print axioms WittModels.card_classes
#print axioms WittModels.card_unoriented
#print axioms common_witt_with_one_iff
#print axioms WittFiber.card_other
