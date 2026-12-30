/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:27:22 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Readings
public import CatLib.Classification.RankFour.TwoDTwo.Basis
import Mathlib.Algebra.Module.Torsion.Field

/-! # Change of coordinates on the right regular paths -/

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

theorem change_inc (g i : Bool) : ((K).col (branch g i)).i =
    ∑ j, pull X g j i • (((J).col (branch g j)).i : W (g,true) ⟶ V ⋙ V) := by
  change transport (presentation A Y (g,true)) (prod (atom Y) (atom Y))
    (∑ j, pull X g j i • ((S.col (branch g j)).i : carrier A Y (g,true) ⟶ Y ⊗ Y)) = _
  rw [sum_transport]
  exact Finset.sum_congr rfl fun j _ => TensorRightComparison.smul _ _ _ _

theorem change_ret (g i : Bool) : ((K).col (branch g i)).r =
    ∑ j, push X g i j • (((J).col (branch g j)).r : V ⋙ V ⟶ W (g,true)) := by
  change transport (prod (atom Y) (atom Y)) (presentation A Y (g,true))
    (∑ j, push X g i j • ((S.col (branch g j)).r : Y ⊗ Y ⟶ carrier A Y (g,true))) = _
  rw [sum_transport]
  exact Finset.sum_congr rfl fun j _ => TensorRightComparison.smul _ _ _ _

theorem change_pass : (K).pass.hom = (c : ℂ) • (J).pass.hom := S.scalePass_hom c

theorem change_back : (K).pass.inv = (↑c⁻¹ : ℂ) • (J).pass.inv :=
  TensorRightComparison.smul _ _ _ _

theorem change_sign {M N : Matrices} (u : (J).Realizes M) (v : (K).Realizes N) :
    N.sign = M.sign :=
  by
    apply smul_left_injective ℂ (u.nz lineState)
    exact (v.unit.read lineState () ((),()) rfl).symm.trans
      (u.unit.read lineState () ((),()) rfl)

theorem change_vacuum {M N : Matrices} (u : (J).Realizes M) (v : (K).Realizes N) :
    N.C = M.C := by
  apply smul_left_injective ℂ (u.nz generator)
  exact ((S.changeBasis X c).vacuum v).symm.trans (S.vacuum u)

end Splitting

namespace Gauge

theorem matrix {D : Type*} [Category* D] [Preadditive D] [Linear ℂ D]
    {M N : Block} {Z T : D} (nz : 𝟙 Z ≠ 0)
    {L L' : Bool → (Z ⟶ T)} {R R' : Bool → (T ⟶ Z)}
    (u : ∀ i j, L j ≫ R i = M i j • 𝟙 Z)
    (v : ∀ i j, L' j ≫ R' i = N i j • 𝟙 Z)
    (A B : Block) (c d : ℂ)
    (p : ∀ j, L' j = c • ∑ t, B t j • L t)
    (q : ∀ i, R' i = d • ∑ r, A i r • R r) :
    N = (c * d) • (A * M * B) := by
  ext i j
  apply smul_left_injective ℂ nz
  dsimp only
  rw [← v,p,q,Linear.smul_comp,Linear.comp_smul,Preadditive.sum_comp]
  simp only [Preadditive.comp_sum,Linear.comp_smul,Linear.smul_comp,u,
    Finset.smul_sum,smul_smul,Matrix.smul_apply,Matrix.mul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum,Finset.sum_smul]
  simp only [mul_comm,mul_left_comm]

end Gauge
end CatLib.RankFour.TwoDTwo
