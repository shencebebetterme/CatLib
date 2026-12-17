/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:51:41 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahFundamentalSum

/-! # Explicit recoupling with the fundamental weight

On the admissible rows `x = d ± 1` and columns `y = b ± 1`, the Racah matrix
is the corresponding submatrix of `[[-D,O],[O,D]]`. The entries are real
square roots of quantum integer ratios, with a minus sign precisely when
both neighbors lie below their central weights.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open Racah

variable {k : ℕ}

/-- Fusing with the fundamental weight gives exactly the adjacent labels
that remain in the level alcove. -/
theorem allows_one_iff (hk : 1 ≤ k) (x d : Weight k) :
    (channels k).allows x ⟨1, by omega⟩ d ↔ x.val + 1 = d.val ∨ d.val + 1 = x.val := by
  rw [allows_iff, fusion_one_right hk]
  simp
  tauto

/-- Closed formula for every admissible coefficient with last input `1`. -/
theorem racahF_one (hk : 1 ≤ k) (a b d x y : Weight k)
    (hab : (channels k).allows a b x) (hxd : (channels k).allows x ⟨1, by omega⟩ d)
    (hby : (channels k).allows b ⟨1, by omega⟩ y) (hay : (channels k).allows a y d) :
    racahF k a b ⟨1, by omega⟩ d x y = fundamentalEntry k a b d x y := by
  rw [racahF, ite_eq_left (by simp [hab, hxd, hby, hay])]
  rw [allows_one_iff hk] at hxd hby
  rw [allows_iff, fusion_eq_one_iff] at hab hay
  obtain ⟨_, ⟨_, _⟩, _, _, _⟩ := hab
  obtain ⟨_, ⟨_, _⟩, _, _, _⟩ := hay
  let p := (a.val+b.val+d.val+1)/2
  have ha : a.val + (p-a.val) = p := by dsimp [p]; omega
  have hb : b.val + (p-b.val) = p := by dsimp [p]; omega
  have hd : d.val + (p-d.val) = p := by dsimp [p]; omega
  have hsum : (p-a.val) + (p-b.val) + (p-d.val) = p+1 := by dsimp [p]; omega
  have h₁ : b.val ≤ k := by omega
  have h₂ : d.val ≤ k := by omega
  have h₃ : x.val ≤ k := by omega
  have h₄ : y.val ≤ k := by omega
  dsimp only [fundamentalEntry, fundamentalDiagonal, fundamentalOff]
  rcases hxd with xd | xd <;> rcases hby with by' | by'
  · rw [ite_eq_left (by omega), ite_eq_right (by omega),
      entry_one_down_up h₁ h₂ h₃ h₄ xd by' ha hb hd hsum (by omega) (by omega) (by omega)]
  · rw [ite_eq_left (by omega), ite_eq_left (by omega),
      entry_one_down_down h₁ h₂ h₃ h₄ xd by' ha hb hd hsum (by omega) (by omega) (by omega)
        (by omega), Complex.ofReal_neg]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      entry_one_up_up h₁ h₂ h₃ h₄ xd by' ha hb hd hsum (by omega) (by omega) (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega),
      entry_one_up_down h₁ h₂ h₃ h₄ xd by' ha hb hd hsum (by omega) (by omega) (by omega)]

end CatLib.SlTwo
