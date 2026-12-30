/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:29:13 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.GaugeAction

/-! # Rotation and vacuum pairing after a basis change -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category MonoidalCategory TensorRightComparison Transition
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A Y : C}

open Gauge
namespace Splitting
variable (S : Splitting A Y) (X : Gauge) (c : ℂˣ)

local notation "U" => tensorRight A
local notation "V" => tensorRight Y
local notation "W" => word U V
local notation "J" => diagram S
local notation "K" => diagram (S.changeBasis X c)

open scoped Matrix

/-- A mixed trivalent channel crosses the line exactly once. -/
def factor (c : ℂˣ) (g : Bool) : ℂ := if g then c.val else 1

theorem rotateIn_change (g i : Bool) :
    (K).rotateIn g i = factor c g • ∑ r, pull X g r i • (J).rotateIn g r := by
  cases g
  · change (J).yFrame.inc generator none ≫ V ◁ₜ ((K).col (branch false i)).i =
      (1 : ℂ) • _
    rw [S.change_inc,sum_left,Preadditive.comp_sum,one_smul]
    simp_rw [Functor.whiskerLeft_smul,Linear.comp_smul]
    rfl
  change ((J).yFrame.inc mixed none ≫ (K).pass.hom ▷ₜ V) ≫
    V ◁ₜ ((K).col (branch true i)).i = (c : ℂ) • _
  rw [S.change_inc,S.change_pass,Functor.whiskerRight_smul,Linear.comp_smul,
    Linear.smul_comp,sum_left,Preadditive.comp_sum]
  simp_rw [Functor.whiskerLeft_smul,Linear.comp_smul]
  rfl

theorem rotateOut_change (g i : Bool) :
    (K).rotateOut g i = (1 : ℂ) • ∑ r, push X g i r • (J).rotateOut g r := by
  rw [one_smul]
  have d : ∀ g, (K).yy.ret generator (branch g i,none) =
      ∑ r, push X g i r • (((J).col (branch g r)).r ▷ₜ V ≫ (J).yRet (g,true) none) := by
    intro p
    change ((K).col (branch p i)).r ▷ₜ V ≫ (K).yRet (p,true) none = _
    rw [S.change_ret,sum_right,Preadditive.sum_comp]
    simp_rw [Functor.whiskerRight_smul,Linear.smul_comp]
    cases p <;> rfl
  cases g <;> exact d _

theorem pair_ret_change (g i j : Bool) :
    (K).pairOut g i j = ∑ r, ∑ t,
      push X g j t • push X g i r • (J).pairOut g r t := by
  cases g
  · change ((K).col (branch false i)).r ▷ₜ V ≫ ((K).col (branch false j)).r = _
    rw [S.change_ret,S.change_ret,sum_right,Preadditive.sum_comp]
    simp_rw [Preadditive.comp_sum,Functor.whiskerRight_smul,Linear.comp_smul,Linear.smul_comp]
    rfl
  change ((K).col (branch true i)).r ▷ₜ V ≫
    U ◁ₜ ((K).col (branch true j)).r ≫ ((J).front mixed).inv = _
  rw [S.change_ret,S.change_ret,sum_right,sum_left,Preadditive.sum_comp]
  simp only [Preadditive.sum_comp,Preadditive.comp_sum,Functor.whiskerRight_smul,
    Functor.whiskerLeft_smul,Linear.comp_smul,Linear.smul_comp]
  rfl

variable {M N : Matrices} (u : S.diagram.Realizes M) (v : (S.changeBasis X c).diagram.Realizes N)
include u v

theorem changeB (g : Bool) :
    N.B g = factor c g • (push X g * M.B g * pull X g) := by
  simpa only [mul_one] using Gauge.matrix (u.nz (g,false)) (u.readB g) (v.readB g)
    (push X g) (pull X g) (factor c g) 1 (S.rotateIn_change X c g) (S.rotateOut_change X c g)

theorem changeP (g : Bool) :
    N.P g = push X g * M.P g * (push X g)ᵀ := by
  ext i j
  apply smul_left_injective ℂ (u.nz generator)
  refine v.readP g i j |>.symm.trans ?_
  rw [S.pair_ret_change]
  change V ◁ₜ ((J).col none).i ≫ _ = _
  simp only [Preadditive.comp_sum,Linear.comp_smul,u.readP,smul_smul,Matrix.mul_apply,
    Matrix.transpose_apply,Finset.sum_smul,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm,mul_left_comm,mul_assoc]
  rfl

end Splitting
end CatLib.RankFour.TwoDTwo
