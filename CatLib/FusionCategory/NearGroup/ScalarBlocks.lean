/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:33:54 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Scalars

/-! # Scalar formulas for the exceptional recoupling blocks -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {I M G D : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Unique D] {N : Rules I M} {S : NearGroup N G}
  {R : N.Recoupling ℂ} {coord : G × D ≃ M}

set_option quotPrecheck false
local notation "β" => S.gXg R
local notation "A" => (S.scalars R coord).phase
local notation "b" => (S.scalars R coord).core
local notation "j₀" => (S.scalars R coord).turn
local notation "w₀" => S.capValue R coord
local notation "v₀" => S.cupValue R coord
local notation "t₀" => S.cross R 0 0
local notation "e" => singleLabel coord

variable (h : S.WeylForm R coord) (vac : S.cross R 0 0 ≠ 0)
include h vac

theorem WeylForm.scalar_cup (a i j : G) :
    S.cup R a (e i) (e j) = β (i-a) (-j) * v₀ := by
  exact congrArg (fun H => H default default) (h.cup_block vac a i j)

variable [Fintype G]

theorem WeylForm.scalar_rotation (a i j : G) :
    S.rotation R a (e i) (e j) = β (-i) (a+j) * ((A j)⁻¹ * j₀) := by
  have inv : (S.phaseAction R coord j)⁻¹ default default = (A j)⁻¹ := by
    rw [h.phaseAction_inv,Matrix.smul_apply,smul_eq_mul]
    change β (-j) j * A (-j) = _
    apply eq_inv_of_mul_eq_one_left
    rw [mul_assoc,← h.scalar_add,neg_add_cancel,scalar_zero]
  simpa only [singleLabel_apply,block_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Fintype.sum_unique,inv] using! congrArg (fun H => H default default)
      (h.rotation_block vac a i j)

variable [DecidableEq G]

theorem WeylForm.scalar_cap (a i j : G) :
    S.cap R a (e i) (e j) = if i+a+j = 0 then A (i+a) * w₀ else 0 := by
  have eq := h.cap_block vac a i j
  split at eq <;> rename_i eij <;>
    simpa only [singleLabel_apply,block_apply,eij,↓reduceIte,Matrix.mul_apply,Fintype.sum_unique,
      Matrix.zero_apply] using! congrArg (fun H => H default default) eq

theorem WeylForm.scalar_core (i j k l : G) :
    S.core R (e i) (e j) (e k) (e l) =
      if i+j = l then β (-k) l * (A j * b (k-j)) else 0 := by
  simp only [singleLabel_apply,h.core_block,Fintype.sum_unique]
  rw [← h.scalar_neg vac]
  rfl

end CatLib.FusionMultiplicity.NearGroup
