/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:28:16 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.GaugeAction

/-! # The slide in two trivalent bases -/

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


private theorem suffix_back (g : Bool) : ((K).suffixA (g,true)).inv =
    (↑c⁻¹ : ℂ) • ((J).suffixA (g,true)).inv := by
  cases g
  · exact S.change_back _ _
  change U ◁ₜ (K).pass.inv ≫ ((J).front mixed).inv =
    (↑c⁻¹ : ℂ) • (U ◁ₜ (J).pass.inv ≫ ((J).front mixed).inv)
  rw [S.change_back,Functor.whiskerLeft_smul,Linear.smul_comp]

theorem slideOut_change (g i : Bool) :
    (K).slideOut g i = (↑c⁻¹ : ℂ) • ∑ r, push X g i r • (J).slideOut g r := by
  change ((K).col (branch g i)).r ▷ₜ U ≫ ((K).suffixA (g,true)).inv = _
  rw [S.change_ret,S.suffix_back,sum_right,Linear.comp_smul,Preadditive.sum_comp]
  simp_rw [Functor.whiskerRight_smul,Linear.smul_comp]
  rfl

private theorem slide_in (D : Diagram U V) (g i : Bool) : D.slideIn g i =
    ((D.front (g,true)).hom ≫ U ◁ₜ (D.col (branch g i)).i) ≫ D.pass.hom ▷ₜ V ≫
      V ◁ₜ D.pass.hom := by
  unfold Diagram.slideIn
  exact assoc _ _ _

theorem slideIn_change (g i : Bool) (v : (c : ℂ)^2 = 1) :
    (K).slideIn g i = (1 : ℂ) • ∑ r, pull X g r i • (J).slideIn g r := by
  rw [slide_in,S.change_inc,S.change_pass,sum_left,Functor.whiskerRight_smul,
    Functor.whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,Linear.comp_smul,Linear.comp_smul,smul_smul,← sq,v,one_smul,
    one_smul,Preadditive.comp_sum,Preadditive.sum_comp]
  simp_rw [Functor.whiskerLeft_smul,Linear.comp_smul,Linear.smul_comp,slide_in]
  cases g <;> rfl

variable {M N : Matrices} (u : S.diagram.Realizes M) (v : (S.changeBasis X c).diagram.Realizes N)
include u v

theorem changeH (g : Bool) (hc : (c : ℂ)^2 = 1) :
    N.H g = (c : ℂ) • (push X g * M.H g * pull X g) := by
  have e : (1 : ℂ) * (↑c⁻¹ : ℂ) = c := by
    rw [one_mul]
    apply mul_right_cancel₀ c.ne_zero
    rw [Units.inv_mul,← sq,hc]
  refine (Gauge.matrix (u.nz (!g,true)) (u.readH g) (v.readH g)
    (push X g) (pull X g) 1 (↑c⁻¹ : ℂ) (fun j => S.slideIn_change X c g j hc)
    (S.slideOut_change X c g)).trans ?_
  rw [e]

theorem change_eta (hc : (c : ℂ)^2 = 1) : N.η = M.η := by
  apply smul_left_injective ℂ (u.nz lineState)
  refine v.read_eta.symm.trans (Eq.trans ?_ u.read_eta)
  change ((J).yFrame.inc mixed none ≫ (K).pass.hom ▷ₜ V) ≫
    V ◁ₜ (K).pass.hom ≫ (J).ya.ret generator (none,()) =
    ((J).yFrame.inc mixed none ≫ (J).pass.hom ▷ₜ V) ≫
    V ◁ₜ (J).pass.hom ≫ (J).ya.ret generator (none,())
  rw [S.change_pass,Functor.whiskerRight_smul,Functor.whiskerLeft_smul,Linear.comp_smul,
    Linear.smul_comp,Linear.smul_comp,Linear.comp_smul,smul_smul,← sq,hc,one_smul]

end Splitting
end CatLib.RankFour.TwoDTwo
