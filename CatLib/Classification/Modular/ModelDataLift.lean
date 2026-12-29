/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:03:30 +08:00
-/
module

public import CatLib.Modular.DataLift
public import CatLib.Models.SlTwo.EvenTransport
public import CatLib.Classification.RankFive.Modular.LevelFourMatrices
public import CatLib.Classification.RankFive.Modular.AdjointRecognition

/-! # Marked modular data of the nonpointed quantum group models

In the odd-level even parts the spin-one phase determines the whole
model. At SU(2) level four both spinors must be distinguished. For the
adjoint SU(3) rule the prescribed bijection may exchange the dual pair.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDataEquiv
open CategoryTheory SlTwo FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

variable {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory ℂ C]
    [BraidedFusionCategory ℂ D] {r : RibbonStructure C} {s : RibbonStructure D}
    (e : ModularDataEquiv ℂ r s) (hm : r.IsModular ℂ)
include hm

theorem lifts_of_adjoint_three (p : Fin 5 ≃ SimpleClass C)
    (hp : categoryTable ℂ p = AdjointThreeFour.rule) : e.Lifts := by
  have hq := (e.table hm p).trans hp
  obtain ⟨F,w⟩ := AdjointThreeFour.marked_braided hp hq r s (e.twist _)
  apply e.lifts_of_braided F
  ext i
  obtain ⟨j,rfl⟩ := p.surjective i
  exact w j

open SlTwo.LevelFour

theorem lifts_of_level_four (p : Weight 4 ≃ SimpleClass C)
    (hp : categoryTable ℂ p = SlTwo.table 4) : e.Lifts := by
  let q := p.trans e.labels
  have hq : categoryTable ℂ q = SlTwo.table 4 := (e.table hm p).trans hp
  obtain ⟨E,w,t⟩ := ribbon_of_three_entries p hp q hq r s
    (e.entry _ _) (e.twist _) (e.twist _)
  refine ⟨E,t,Equiv.ext fun i => ?_⟩
  obtain ⟨j,rfl⟩ := p.surjective i
  exact SimpleClass.eq_of_iso (SimpleClass.mapRepIso E.equiv.functor (p j) ≪≫ (w j).some)

/-- On the odd-level even parts, one nontrivial twist determines the
orientation. Every tensor equivalence preserves the standard numbering. -/
theorem lifts_of_even {k : ℕ} (odd : k % 2 = 1) (pos : 3 ≤ k)
    (p : Fin (k/2+1) ≃ SimpleClass C) (hp : categoryTable ℂ p = evenTable k) : e.Lifts := by
  let q := p.trans e.labels
  have hq : categoryTable ℂ q = evenTable k := (e.table hm p).trans hp
  have h := (even_ribbon_iff_twist_two odd pos p hp q hq r s).mpr (e.twist _)
  obtain ⟨E,t⟩ := (RibbonStructure.equivalentOver_iff_isRibbonEquivalent ℂ r s).mpr h
  refine ⟨E,t,Equiv.ext fun i => ?_⟩
  obtain ⟨j,rfl⟩ := p.surjective i
  exact even_label_map odd p q hp hq E.equiv j

end CatLib.ModularDataEquiv
