/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:25:23 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.Core
public import CatLib.Classification.RankFive.Izumi.Action.SingleBlock
public import CatLib.Classification.RankFive.Izumi.Action.Copies

/-! # The vacuum contraction determines the orthogonal form on copies -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem outgoing_ne : outgoing 0 0 0 ≠ 0 := by
  have ht := t_pos .six
  norm_num [outgoing,wave,Coeff.value,Coeff.realPart,Coeff.ground]
  positivity

variable {u : Gauge} {U : Matrix (Fin 2) (Fin 2) ℂ}
    (s : SingleBlock u (block U))
include s

theorem SingleBlock.orthogonal (h : Fixes u) : U * Uᵀ = 1 := by
  ext i j
  have e := (s.Xy (by decide : (0 : Label) ≠ 3) (slot 0 i) (slot 0 j)).mp (h.equation ..)
  rw [block_pair_row_slot] at e
  simp only [outgoing_slot (by decide : (0 : Label) ≠ 3)] at e
  have t := outgoing_ne
  apply mul_right_cancel₀ t
  rw [Matrix.mul_apply,Matrix.one_apply]
  simpa [← Finset.sum_mul,ite_mul] using e

theorem SingleBlock.incoming (orth : U * Uᵀ = 1) (g : Label) (hg : g ≠ 3) (k l : Fin 6) :
    Equation u 3 3 3 3 g 3 0 0 k l := by
  obtain ⟨k,a,rfl⟩ : ∃ k' a, k = slot k' a := ⟨_,_,(slot_surj _).symm⟩
  obtain ⟨l,b,rfl⟩ : ∃ l' b, l = slot l' b := ⟨_,_,(slot_surj _).symm⟩
  rw [s.xX hg,block_pair_col_slot]
  simp only [incoming_slot hg]
  exact (copies_col U orth _ _ _).symm

theorem SingleBlock.outgoing (orth : U * Uᵀ = 1) (g : Label) (hg : g ≠ 3) (i j : Fin 6) :
    Equation u 3 3 3 3 3 g i j 0 0 := by
  obtain ⟨i,a,rfl⟩ : ∃ i' a, i = slot i' a := ⟨_,_,(slot_surj _).symm⟩
  obtain ⟨j,b,rfl⟩ : ∃ j' b, j = slot j' b := ⟨_,_,(slot_surj _).symm⟩
  rw [s.Xy hg,block_pair_row_slot]
  simp only [outgoing_slot hg]
  exact copies_row U orth _ _ _

theorem SingleBlock.turn (g : Label) (hg : g ≠ 3) (i j : Fin 6) :
    Equation u 3 3 3 g 3 3 i 0 j 0 := by
  obtain ⟨i,a,rfl⟩ : ∃ i' a, i = slot i' a := ⟨_,_,(slot_surj _).symm⟩
  obtain ⟨j,b,rfl⟩ : ∃ j' b, j = slot j' b := ⟨_,_,(slot_surj _).symm⟩
  rw [s.XXXg hg,block_row,block_col]
  simp [face_XXXg hg,turn_slot,mul_comm]

end CatLib.IzumiXu.Action
