/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:35:23 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.ReducedGauge
public import CatLib.FusionCategory.NearGroup.ReducedBlocks

/-! # The action of a common change of character basis -/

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
variable {D : Type} [DecidableEq G] [Fintype G] [Fintype D] [DecidableEq D]
  {coord : G × D ≃ M}
  (U : (Matrix D D ℂ)ˣ)

local notation "T" => S.reducedGauge coord U • R

theorem reduced_gXg :
    S.gXg (T) = S.gXg R :=
  funext fun a => funext fun b => S.basis_gXg R _ a b

theorem reduced_vacuum :
    S.cross (T) 0 0 = S.cross R 0 0 :=
  S.basis_cross R _ 0 0

theorem reduced_phaseAction (a : G) :
    S.phaseAction (T) coord a * U.val = U.val * S.phaseAction R coord a := by
  have e := congrArg (fun H => block coord H a 0) (S.basis_right R (expandUnit coord U) a)
  change block coord (S.right (T) a * expand coord U.val) a 0 =
    block coord (expand coord U.val * S.right R a) a 0 at e
  rw [block_mul_expand,block_expand_mul] at e
  exact e

theorem reduced_rotation :
    S.baseRotation (T) coord * U.val = U.val * S.baseRotation R coord := by
  have e := congrArg (fun H => block coord H 0 0) (S.basis_rotation R (expandUnit coord U) 0)
  change block coord (S.rotation (T) 0 * expand coord U.val) 0 0 =
    block coord (expand coord U.val * S.rotation R 0) 0 0 at e
  rw [block_mul_expand,block_expand_mul] at e
  exact e

theorem reduced_pairing :
    S.pairingForm (T) coord = U.val * (S.pairingForm R coord * U.valᵀ) := by
  have e := congrArg (fun H => block coord H 0 0) (S.basis_cap R (expandUnit coord U) 0)
  change block coord (S.cap (T) 0) 0 0 =
    block coord (expand coord U.val * (S.cap R 0 * (expand coord U.val)ᵀ)) 0 0 at e
  rw [block_expand_mul,block_mul_expand_transpose] at e
  exact e

variable {S R} (h : S.WeylForm R coord)
include h

theorem WeylForm.rebase : S.WeylForm (T) coord := by
  refine ⟨S.basis_normal R _ h.toNormal,?_,?_,?_⟩
  · rw [S.reduced_gXg]
    exact h.separates
  · intro a
    rw [S.reduced_gXg,← h.left]
    apply (expandUnit coord U).isUnit.mul_left_inj.mp
    rw [reducedGauge,S.basis_left]
    apply block_ext coord
    intro i j
    rw [h.mul_left_block,h.block_mul_left]
    change _ • block coord (expand coord U.val) i j = _ • block coord (expand coord U.val) i j
    rw [block_expand]
    split
    · rename_i q
      rw [q]
    · simp
  · intro a
    rw [← h.middle]
    apply (expandUnit coord U).isUnit.mul_left_inj.mp
    rw [reducedGauge,S.basis_middle]
    apply block_ext coord
    intro i j
    rw [h.mul_middle_block,h.block_mul_middle]
    change block coord (expand coord U.val) i (j+a) =
      block coord (expand coord U.val) (i-a) j
    simp only [block_expand,sub_eq_iff_eq_add]

end CatLib.FusionMultiplicity.NearGroup
