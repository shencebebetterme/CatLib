/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:26:03 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.Core
public import CatLib.Classification.RankFive.Izumi.Action.Residues

/-! # Copy changes intertwine left, middle and right translation -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {u : Gauge} {U : Matrix (Fin 2) (Fin 2) ℂ}
    (s : SingleBlock u (block U))

@[simp] theorem block_shift (U : Matrix (Fin 2) (Fin 2) ℂ) (g : Label) (i j : Fin 6) :
    block U (shift g i) (shift g j) = block U i j := by simp [block,shift_residue]

private theorem same {i j : Fin 6} (h : residue i = residue j) :
    i.val ≡ j.val [MOD 3] := congrArg Fin.val h

private theorem tran_eq (g : Label) (i j : Fin 6) :
    i.val = translate j.val g.val ↔ i = shift g j := by
  change i.val = (shift g j).val ↔ _
  exact Fin.val_inj

include s

theorem SingleBlock.left_action (g : Label) (hg : g ≠ 3) (i j : Fin 6) :
    Equation u g 3 3 3 3 3 0 i j 0 := by
  rw [s.gXX hg]
  simp [face_gXX hg]
  by_cases h : residue i = residue j
  · rw [wave_eq ((Nat.ModEq.refl (2*g.val)).mul (same h)),mul_comm]
  · simp [block,h]

theorem SingleBlock.middle_action (g : Label) (hg : g ≠ 3) (i j : Fin 6) :
    Equation u 3 g 3 3 3 3 0 i 0 j := by
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective (shift_injective g) i
  rw [s.XgX hg]
  simp [face_XgX hg,tran_eq,(shift_injective g).eq_iff]

theorem SingleBlock.right_action (g : Label) (hg : g ≠ 3) (i j : Fin 6) :
    Equation u 3 3 g 3 3 3 i 0 0 j := by
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective (shift_injective g) i
  rw [s.XXg hg]
  simp [face_XXg hg,tran_eq,(shift_injective g).eq_iff]
  by_cases h : residue i = residue j
  · rw [wave_eq ((Nat.ModEq.refl g.val).mul ((Nat.ModEq.refl (2*g.val)).add (same h))),mul_comm]
  · simp [block,h]

end CatLib.IzumiXu.Action
