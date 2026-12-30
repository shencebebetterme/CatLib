/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:24:35 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.RightAction
public import CatLib.FusionCategory.NearGroup.Rotation

/-! # The rotation matrix from the trivial-character corner -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling ℂ)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

open Matrix
variable {D : Type} (coord : G × D ≃ M)

local notation "β" => S.gXg R
local notation "A" => S.phaseAction R coord
local notation "J" => S.rotation R 0
local notation "W" => S.cap R 0
local notation "J₀" => S.baseRotation R coord
local notation "W₀" => S.pairingForm R coord

variable {S R coord} (h : S.WeylForm R coord)
include h

variable (vac : S.cross R 0 0 ≠ 0)
include vac

theorem WeylForm.rotation_translate (i j : G) :
    block coord J i j = β i (-j) • block coord J 0 j := by
  have e := congrArg (fun H => block coord H i j) (h.middle_rotation vac i)
  rw [h.block_mul_left,h.mul_middle_block,sub_self] at e
  exact e.symm

theorem WeylForm.rotation_zero (i : G) : block coord J i 0 = J₀ := by
  rw [h.rotation_translate vac,neg_zero,S.gXg_zero',one_smul]
  rfl

variable [Fintype G] [Fintype D]

theorem WeylForm.rotation_corner (j : G) :
    A j * block coord J 0 j = J₀ := by
  have e := congrArg (fun H => block coord H j 0) (h.right_rotation vac j)
  rw [h.block_mul_middle,zero_add,h.mul_right_block,sub_self,S.gXg_zero,
    one_smul,h.rotation_zero vac] at e
  exact e

variable [DecidableEq D]

theorem WeylForm.rotation_corner' (j : G) :
    block coord J 0 j = (A j)⁻¹ * J₀ := by
  apply (h.phaseAction_unit j).mul_right_inj.mp
  rw [h.rotation_corner vac,← mul_assoc,
    mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (h.phaseAction_unit j)),one_mul]

omit vac [Fintype G] [Fintype D] [DecidableEq D] in
theorem WeylForm.phase_neg (a b : G) : β (-a) b = β a (-b) := by
  apply mul_left_cancel₀ (S.gXg_ne R a b)
  rw [← h.gXg_add,← h.gXg_add',add_neg_cancel,add_neg_cancel,S.gXg_zero,S.gXg_zero']

theorem WeylForm.rotation_block (a i j : G) :
    block coord (S.rotation R a) i j = β (-i) (a+j) • ((A j)⁻¹ * J₀) := by
  rw [← h.left_rotation,h.mul_left_block,h.rotation_translate vac,h.rotation_corner' vac,
    h.symmetric a (-i),← h.phase_neg i j,smul_smul,← h.gXg_add']

end CatLib.FusionMultiplicity.NearGroup
