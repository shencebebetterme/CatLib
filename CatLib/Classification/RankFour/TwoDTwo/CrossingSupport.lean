/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:51:01 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Coordinates

/-! # Support of the crossing matrices -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category Transition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
attribute [local instance] Transition.post_linear Transition.pre_linear
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

namespace Matrices.Admissible
variable {M : Matrices} (h : M.Admissible)

include h

theorem acrossA : Supported (AStep.mul leftStep) (leftStep.mul AStep) M.acrossA := by
  rintro ⟨g,_|_⟩ ⟨_,s⟩ ⟨r,_⟩ n
  · simp [Matrices.acrossA] at n
    obtain ⟨rfl,rfl⟩ := n
    cases g <;> exact ⟨rfl,rfl,rfl⟩
  cases g <;> exact h.pass _ _ _ n

theorem acrossY : Supported (YStep.mul leftStep) (leftStep.mul YStep) M.acrossY := by
  rintro ⟨g,_|_⟩ ⟨s,t⟩ ⟨r,l⟩ n
  · simp [Matrices.acrossY] at n
    obtain ⟨rfl,rfl,rfl⟩ := n
    cases g <;> exact ⟨rfl,rfl,rfl⟩
  have e := h.square s (g,true) t (r,l) n
  cases g <;> rcases s with _|⟨_|_,u⟩ <;> exact e

end Matrices.Admissible
end CatLib.RankFour.TwoDTwo
