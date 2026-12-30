/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:25:51 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Blocks

/-! # Reading the rotation, slide, and pairing in split projections -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category Transition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
attribute [local instance] Transition.post_linear Transition.pre_linear
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

namespace Diagram
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {A Y : C ⥤ C} [A.Additive] [Y.Additive] [A.Linear ℂ] [Y.Linear ℂ]
    (D : Diagram A Y)
local notation "N" => word A Y

/-- Left path in the slide matrix. -/
def slideIn (g i : Bool) : N (!g,true) ⟶ Y ⋙ Y ⋙ A :=
  D.ay.inc generator ((),branch g i) ≫ Y ◁ₜ D.pass.hom

def slideOut (g i : Bool) : Y ⋙ Y ⋙ A ⟶ N (!g,true) :=
  D.ya.ret generator (branch g i,())

/-- The one-line source of a rotation path. -/
def rotateIn (g i : Bool) : N (g,false) ⟶ Y ⋙ Y ⋙ Y := by
  cases g
  · exact (D.normal generator).inc generator none ≫ Y ◁ₜ (D.col (branch false i)).i
  exact (D.normal mixed).inc generator none ≫ Y ◁ₜ (D.col (branch true i)).i

def rotateOut (g i : Bool) : Y ⋙ Y ⋙ Y ⟶ N (g,false) := by
  cases g
  · exact D.yy.ret generator (branch false i,none)
  exact D.yy.ret generator (branch true i,none)

def pairOut (g i j : Bool) : Y ⋙ Y ⋙ Y ⟶ Y := by
  cases g
  · exact D.yy.ret generator (branch false i,branch false j)
  exact D.yy.ret generator (branch true i,branch true j)

namespace Realizes
variable {D} {M : Matrices} (R : D.Realizes M)
include R
omit [A.Linear ℂ] [Y.Linear ℂ]

theorem readH (g i j : Bool) :
    D.slideIn g j ≫ D.slideOut g i = M.H g i j • 𝟙 (N (!g,true)) := by
  unfold slideIn slideOut
  rw [assoc]
  have e := R.pass.read generator ((),branch g j) (branch g i,()) rfl
  rw [show D.ay.inclusion generator ((YStep.mul AStep).target generator (branch g i,()))
    ((),branch g j) = D.ay.inc generator ((),branch g j) from
    D.ay.inclusion_self generator ((),branch g j)] at e
  exact e

theorem readB (g i j : Bool) :
    D.rotateIn g j ≫ D.rotateOut g i = M.B g i j • 𝟙 (N (g,false)) := by
  have e := (R.square (branch g j)).read generator none (branch g i,none) rfl
  cases g
  · unfold rotateIn
    rw [assoc]
    exact (congrArg (· ≫ _) ((D.normal generator).inclusion_self generator none).symm).trans e
  unfold rotateIn
  rw [assoc]
  exact (congrArg (· ≫ _) ((D.normal mixed).inclusion_self generator none).symm).trans e

theorem readP (g i j : Bool) :
    Y ◁ₜ (D.col none).i ≫ D.pairOut g i j = M.P g i j • 𝟙 Y := by
  have e := (R.square none).read generator none (branch g i,branch g j) rfl
  cases g <;> erw [Frame.inclusion_self] at e <;> exact (id_comp _).symm.trans e

theorem read_eta :
    D.ay.inc generator ((),none) ≫ (Y ◁ₜ D.pass.hom) ≫ D.ya.ret generator (none,()) =
      M.η • 𝟙 A := by
  have e := R.pass.read generator ((),none) (none,()) rfl
  exact (congrArg (· ≫ _) (D.ay.inclusion_self generator ((),none)).symm).trans e

end Realizes
end Diagram
end CatLib.RankFour.TwoDTwo
