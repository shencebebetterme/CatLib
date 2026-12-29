/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:27:25 +08:00
-/
import CatLib.Classification.Modular.SuperWittCounts
import CatLib.Classification.Modular.SuperWittOverlap

/-! # Exact ordinary and super-Witt classes of low-rank modular categories -/

noncomputable section
open CategoryTheory CatLib CatLib.Witt CatLib.LowRankModular CatLib.SuperWitt
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

example : Nat.card finitePart = 512 ∧ Nat.card superFinite = 32 :=
  ⟨card_finitePart,card_superFinite⟩

example : ((Fin 16 → ℤ) × (ZMod 16 × ZMod 2) × ZMod 4 × ZMod 2 × ZMod 2) ≃+
    wittSubgroup := wittCoordinates

example : ((Fin 16 → ℤ) × ZMod 2 × ZMod 4 × ZMod 2 × ZMod 2) ≃+
    superSubgroup := superCoordinates

example (a : FiniteCoordinates) (u : Fin 16 → ℤ) :
    baseChange ℂ (wittCoordinates (u,a)).val = (superCoordinates (u,a.project)).val :=
  baseChange_wittCoordinates _ _

example {X : Witt.Model ℂ} (r : RibbonStructure X.C) (hi : Nat.card (SimpleClass X.C) ≤ 5)
    (a : IsCompletelyAnisotropic ℂ X.C) :
    IsOfFinAddOrder (baseChange ℂ (classOf X)) ↔ IsNilpotentFusion X.C :=
  (baseChange_torsion_iff _).trans (torsion_iff_nilpotent (X:=X) (model_mem (X:=X) r hi) a)

example {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {r : RibbonStructure C} (m : r.IsModular ℂ) (hi : Nat.card (SimpleClass C) ≤ 5) :
    (∃! i : GeneratorLabel, i.value = m.wittClass) ∧
      (∃! j : SuperLabel, j.value = baseChange ℂ m.wittClass) := by
  refine ⟨unique_generator m hi,m.superLabel hi,m.superLabel_value hi,?_⟩
  exact fun _ h => SuperLabel.value_injective (h.trans (m.superLabel_value hi).symm)

example (i : GeneratorLabel) : ∃ X : WittModels 2, X.witt = i.value := i.realize

example : Nat.card (Quotient (WittModels.superSetoid 1)) = 50 ∧
    Nat.card (Set.range (WittModels.superWitt (l:=2))) = 50 :=
  ⟨WittModels.card_superClasses (by decide),WittModels.card_superImage le_rfl⟩

example :
    Nat.card {i : WittLabel // addOrderOf i.value = 1} = 1 ∧
    Nat.card {i : WittLabel // addOrderOf i.value = 2} = 3 ∧
    Nat.card {i : WittLabel // addOrderOf i.value = 4} = 4 ∧
    Nat.card {i : WittLabel // addOrderOf i.value = 8} = 6 ∧
    Nat.card {i : WittLabel // addOrderOf i.value = 16} = 8 ∧
    Nat.card {i : WittLabel // addOrderOf i.value = 0} = 48 := exact_orders

example : Nat.card {i : SuperLabel // IsOfFinAddOrder i.value} = 6 ∧
    Nat.card {i : SuperLabel // ¬ IsOfFinAddOrder i.value} = 44 :=
  SuperLabel.order_counts

example {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5) (i : GeneratorLabel) :
    i.value ∈ wittAt n ↔ i.rank = n ∨ i.shared = true ∧ n = 5 := i.mem_iff lo hi

example :
    Nat.card (superWittAt 2) = 5 ∧ Nat.card (superWittAt 3) = 9 ∧
    Nat.card (superWittAt 4) = 19 ∧ Nat.card (superWittAt 5) = 20 := super_counts_by_rank

example : Nat.card {x : wittAt 4 // IsOfFinAddOrder x.val} = 8 ∧
    Nat.card {x : superWittAt 4 // IsOfFinAddOrder x.val} = 1 := by
  rw [ordinary_torsion_count (by decide : 2 ≤ 4) (by decide),
    super_torsion_count (by decide : 2 ≤ 4) (by decide)]
  have h := torsion_counts_by_rank
  simp only [Prod.mk.injEq] at h
  exact ⟨h.1.2.2.1,h.2.2.2.1⟩

example {x : SuperWittGroup ℂ} :
    x ∈ superWittAt 3 ∧ x ∈ superWittAt 4 ↔ x = 0 := by
  rw [common_super_iff (by decide : 2 ≤ 3) (by decide : 3 < 4) (by decide)]
  norm_num

example {x : SuperWittGroup ℂ} :
    x ∈ superWittAt 3 ∧ x ∈ superWittAt 5 ↔
      ∃ i, baseChange ℂ (LowRankPointed.Three.value i) = x := by
  rw [common_super_iff (by decide : 2 ≤ 3) (by decide : 3 < 5) (by decide)]
  norm_num
