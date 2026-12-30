/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:56:29 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.NormalCrossing
public import CatLib.CategoryTheory.Linear.TransitionInterchangeSupport

/-! # Right recoupling equations for the 2D2 rule

Use left multiplication by `Y` on the component at `Y`. Naturality
with respect to the three types of generator gives the overlapping
reductions of `YYAA`, `YYYA`, and `YYYY`. These equations hold for
every choice of bases in the two multiplicity spaces.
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


namespace Matrices

/-- Coherence equations for a single prefix and the three elementary
translations. The zero entries are included. -/
structure Coherent (M : Matrices) : Prop extends M.Admissible where
  yyAA : Compatible leftStep acrossEmpty
    (Crossing.mul AStep M.acrossA M.acrossA) M.unit generator
  yyyA : Compatible leftStep (Crossing.mul AStep M.acrossA M.acrossY)
    (Crossing.mul YStep M.acrossY M.acrossA) M.pass generator
  yyyy : ∀ s, Compatible leftStep (M.acrossOut s)
    (Crossing.mul YStep M.acrossY M.acrossY) (M.square s) generator

end Matrices

namespace Diagram.Realizes
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {A Y : C ⥤ C} [A.Additive] [Y.Additive] [A.Linear ℂ] [Y.Linear ℂ]
    (D : Diagram A Y)
variable {D} {M : Matrices} (R : D.Realizes M)
include R

theorem coherent : M.Coherent := by
  have a := R.acrossA
  have y := R.acrossY
  have e := R.valid.acrossA
  have f := R.valid.acrossY
  have ha := fun i s t n => (e i s t n).2.2
  have hy := fun i s t n => (f i s t n).2.2
  exact ⟨R.valid,
    D.acrossEmpty.extended (a.mul a ha) R.unit R.nz R.valid.unit (e.mul e) _ (fun _ => rfl),
    (a.mul y ha).extended (y.mul a hy) R.pass R.nz R.valid.pass (f.mul e) _ (fun _ => rfl),
    fun s => (R.acrossOut s).extended (y.mul y hy) (R.square s) R.nz (R.valid.square s)
      (f.mul f) _ (fun _ => rfl)⟩

end Diagram.Realizes
end CatLib.RankFour.TwoDTwo
