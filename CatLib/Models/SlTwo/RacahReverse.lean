/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:49:06 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahSymmetry

/-! # A tetrahedral symmetry preserving both intermediate labels

Reversing all four external weights leaves `Fᵈₐᵦ꜀[x,y]` unchanged.
In particular an occurrence of the fundamental weight as the middle
input can be moved to the final input without extra dimension factors.
-/

@[expose] public section
namespace CatLib.SlTwo
namespace Racah

theorem alternating_reverse (k p₁ p₂ p₃ p₄ q₁ q₂ q₃ : ℕ) :
    alternating k p₁ p₂ p₃ p₄ q₁ q₂ q₃ = alternating k p₂ p₁ p₃ p₄ q₁ q₃ q₂ := by
  unfold alternating
  rw [max_comm p₁ p₂, min_comm q₂ q₃]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  ac_rfl

theorem entry_reverse (k a b c d x y : ℕ) : entry k a b c d x y = entry k d c b a x y := by
  unfold entry
  rw [show d+c+b+a = a+b+c+d by omega, show d+c+x = x+c+d by omega,
    show x+b+a = a+b+x by omega, show c+b+y = b+c+y by omega,
    show d+y+a = a+y+d by omega, show d+x+b+y = b+x+d+y by omega,
    show c+x+a+y = a+x+c+y by omega, alternating_reverse,
    deltaSq_reflect k d c x, deltaSq_reflect k x b a, deltaSq_swap k c b y,
    deltaSq_reflect k d y a]
  congr 3
  ac_rfl

end Racah

/-- Reversing the four external labels preserves the entire Racah matrix. -/
theorem racahF_reverse (k : ℕ) (a b c d x y : Weight k) :
    racahF k a b c d x y = racahF k d c b a x y := by
  unfold racahF
  rw [Racah.entry_reverse, channels_reflect k d c x, channels_reflect k x b a,
    channels_symmetric k c b, channels_reflect k d y a, Bool.and_comm
      ((channels k).allows x c d) ((channels k).allows a b x)]

/-- Swapping the middle input with the output transposes the Racah matrix. -/
theorem racahF_swap_output (k : ℕ) (a b c d x y : Weight k) :
    racahF k a b c d x y = racahF k a d c b y x := by
  rw [racahF_reverse, racahF_reflect, racahF_reverse]

end CatLib.SlTwo
