/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:50:38 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Normal

/-! # Coordinates and the generator crossing

The coordinates describe three kinds of right translations, the line
inclusion, passage past the generator, and the five square inclusions.
The crossing of a left generator with a right step can be read directly
from these coordinates once the line passage has been normalized.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category Transition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
attribute [local instance] Transition.post_linear Transition.pre_linear
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight


/-- Matrices in the right regular frames. -/
structure Matrices where
  unit : Entries ℂ State Unit (Unit × Unit)
  pass : Entries ℂ State (Unit × Slot) (Slot × Unit)
  square : Slot → Entries ℂ State Slot (Slot × Slot)

namespace Matrices
variable (M : Matrices)

def acrossA : Crossing ℂ State Unit Slot := fun i p q =>
  if i.2 then M.pass i ((),p.2) (q.1,()) else if p.2 = none ∧ q.1 = none then 1 else 0

def acrossY : Crossing ℂ State Slot Slot := fun i p q =>
  if i.2 then M.square p.1 i p.2 q else if p.1 = none ∧ q.1 = none ∧ p.2 = q.2 then 1 else 0

structure Admissible : Prop where
  unit : Supported (Transition.trivial State) (AStep.mul AStep) M.unit
  pass : Supported (AStep.mul YStep) (YStep.mul AStep) M.pass
  square : ∀ s, Supported (normalStep (out s)) (YStep.mul YStep) (M.square s)

end Matrices

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {A Y : C ⥤ C} [A.Additive] [Y.Additive] [A.Linear ℂ] [Y.Linear ℂ]
    (D : Diagram A Y)

namespace Diagram

/-- Fix the scaling of the commutation with the invertible letter. -/
def Balanced : Prop :=
  Y ◁ₜ D.line.hom = D.line.hom ▷ₜ Y ≫ A ◁ₜ D.pass.hom ≫ D.pass.hom ▷ₜ A

/-- All three types of right translation are represented in splittings. -/
structure Realizes (M : Matrices) : Prop where
  nz : ∀ i, 𝟙 (word A Y i) ≠ 0
  balanced : D.Balanced
  valid : M.Admissible
  unit : (empty A Y).Represents D.aa (lift D.line.hom) M.unit
  pass : D.ay.Represents D.ya (lift D.pass.hom) M.pass
  square : ∀ s, (D.normal (out s)).Represents D.yy (lift (D.col s).i) (M.square s)

end Diagram
end CatLib.RankFour.TwoDTwo
