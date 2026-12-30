/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:25:48 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.GaugeAction
public import CatLib.Classification.RankFour.TwoDTwo.Channels
public import CatLib.LinearAlgebra.DiagonalCongruence

/-! # A diagonal gauge on the mixed corner of the recoupling matrix

The paths going through two odd channels and those through two even
channels have the same end label. Their comparison transforms by two
inverse odd and two direct even scale factors.
-/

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


namespace Diagram
variable (D : Diagram (tensorRight A) (tensorRight Y))

local notation "V" => tensorRight Y

def oddPath (k l : Bool) : V ⟶ V ⋙ V ⋙ V :=
  (D.normal mixed).inc generator (branch true l) ≫ V ◁ₜ (D.col (branch true k)).i

def evenPath (i j : Bool) : V ⋙ V ⋙ V ⟶ V :=
  D.yy.ret generator (branch false i,branch false j)

theorem Realizes.corner {D : Diagram (tensorRight A) (tensorRight Y)} {M : Matrices}
    (u : D.Realizes M) (i j k l : Bool) :
    D.oddPath k l ≫ D.evenPath i j = M.F (false,i) (false,j) (true,k) (true,l) • 𝟙 V := by
  have e := (u.square (branch true k)).read generator (branch true l)
    (branch false i,branch false j) rfl
  unfold oddPath evenPath
  rw [assoc]
  exact (congrArg (· ≫ _) ((D.normal mixed).inclusion_self generator (branch true l)).symm).trans e

end Diagram

namespace Gauge

def scaling (x : Bool → Bool → ℂˣ) : Gauge := fun g => diagonalUnits (x g)

end Gauge

open Gauge
namespace Splitting
variable (S : Splitting A Y) (x : Bool → Bool → ℂˣ)

local notation "U" => tensorRight A
local notation "V" => tensorRight Y
local notation "J" => diagram S
local notation "K" => diagram (S.changeBasis (scaling x) 1)

theorem scale_inc (g i : Bool) : ((K).col (branch g i)).i =
    ((x g i)⁻¹).val • ((J).col (branch g i)).i := by
  rw [S.change_inc,show pull (scaling x) g = Matrix.diagonal (fun j => ((x g j)⁻¹).val) from rfl]
  simp [Matrix.diagonal_apply,ite_smul]

theorem scale_ret (g i : Bool) : ((K).col (branch g i)).r =
    (x g i).val • ((J).col (branch g i)).r := by
  rw [S.change_ret,show push (scaling x) g = Matrix.diagonal (fun j => (x g j).val) from rfl]
  simp [Matrix.diagonal_apply,ite_smul]

theorem scale_oddPath (k l : Bool) : (K).oddPath k l =
    (((x true l)⁻¹).val * ((x true k)⁻¹).val) • (J).oddPath k l := by
  change ((((J).front mixed).hom ≫ U ◁ₜ ((K).col (branch true l)).i) ≫
    (K).pass.hom ▷ₜ V) ≫ V ◁ₜ ((K).col (branch true k)).i = _
  rw [S.scale_inc,S.scale_inc,S.change_pass,Units.val_one,one_smul,
    Functor.whiskerLeft_smul,Functor.whiskerLeft_smul,Linear.comp_smul,
    Linear.comp_smul,Linear.smul_comp,Linear.smul_comp,smul_smul,mul_comm]
  rfl

theorem scale_evenPath (i j : Bool) : (K).evenPath i j =
    ((x false i).val * (x false j).val) • (J).evenPath i j := by
  change ((K).col (branch false i)).r ▷ₜ V ≫ ((K).col (branch false j)).r = _
  rw [S.scale_ret,S.scale_ret,Functor.whiskerRight_smul,Linear.smul_comp,
    Linear.comp_smul,smul_smul]
  rfl

theorem changeCorner {M N : Matrices} (u : S.diagram.Realizes M) (v : (K).Realizes N)
    (i j : Bool) :
    N.F (false,i) (false,i) (true,j) (true,j) =
      ((x false i).val^2 * ((x true j)⁻¹).val^2) * M.F (false,i) (false,i) (true,j) (true,j) := by
  apply smul_left_injective ℂ (show 𝟙 V ≠ 0 from u.nz generator)
  dsimp only
  rw [← v.corner,S.scale_oddPath,S.scale_evenPath,Linear.smul_comp,Linear.comp_smul,
    u.corner,smul_smul,smul_smul,sq,sq]
  ac_rfl

end Splitting
end CatLib.RankFour.TwoDTwo
