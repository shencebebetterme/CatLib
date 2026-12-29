/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:07:11 +08:00
-/
module

public import CatLib.Models.RankFour.InvolutionSymbols

/-! # Recoupling on the even part at level six

The catalogue ordering is `1, g, X, Y`. The invertible object `g`
interchanges `X` and `Y`, and `X ⊗ X = 1 + X + Y`. We keep the full
pentagon, including its zero extensions, throughout the reduction.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix

export FreeInvolution (Label Symbol toggle)
abbrev allows := FreeInvolution.allows false
abbrev Admissible := FreeInvolution.Admissible false
theorem unit_left : ∀ a b, allows 0 a b ↔ a = b := FreeInvolution.unit_left false
theorem unit_right : ∀ a b, allows a 0 b ↔ a = b := FreeInvolution.unit_right false
theorem toggle_left : ∀ a b, allows 1 a b ↔ a = toggle b := FreeInvolution.toggle_left false

namespace Admissible
variable {F : Symbol} (h : Admissible F)
include h

theorem first_channel : F 2 2 2 2 0 2 ≠ 0 :=
  left_ne_zero_of_mul (left_ne_zero_of_mul (h.vacuum_path 2 2))

theorem second_channel : F 2 2 2 2 0 3 ≠ 0 :=
  left_ne_zero_of_mul (left_ne_zero_of_mul (h.vacuum_path 3 3))

end Admissible
end CatLib.RankFour.AdjointSix
