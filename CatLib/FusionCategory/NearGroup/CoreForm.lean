/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:27:23 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.ReducedBlocks
public import CatLib.FusionCategory.NearGroup.CorePentagons

/-! # Translation and support of the reduced four-slot associator -/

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
local notation "Z" => S.core R
local notation "β" => S.gXg R
variable {D : Type} (coord : G × D ≃ M)

/-- Only one of the four group coordinates remains free. -/
def reducedCore (k : G) (d e f p : D) :=
  Z (coord (0,d)) (coord (0,e)) (coord (k,f)) (coord (0,p))

variable {S R coord} (h : S.WeylForm R coord)
include h

theorem WeylForm.core_support {i j k l : M} (nz : Z i j k l ≠ 0) :
    (coord.symm i).1 + (coord.symm j).1 = (coord.symm l).1 := by
  apply neg_injective
  rw [neg_add]
  apply h.phase_ext
  intro a
  have eq := S.core_left R a i j k l
  simp [h.left,Matrix.diagonal_apply] at eq
  rw [h.gXg_add']
  apply mul_right_cancel₀ nz
  rw [eq,mul_comm]

theorem WeylForm.shift_core (a : G) (i j k l : M) :
    Z i j k (shift coord l (-a)) = β a (-(coord.symm k).1) * Z (shift coord i a) j k l := by
  have eq := S.core_middle R a i j k l
  have w (t : M) : S.middle R a t l =
      if shift coord l (-a) = t then 1 else 0 := by
    change (S.middle R a)ᵀ l t = _
    rw [h.middle_transpose,h.middle]
    rfl
  simp only [w] at eq
  simpa [h.middle,h.left,Matrix.diagonal_apply,mul_comm] using eq.symm

theorem WeylForm.core_first (i j k : G) (d e f p : D) :
    Z (coord (i,d)) (coord (j,e)) (coord (k,f)) (coord (i+j,p)) =
      β i (-k) * Z (coord (0,d)) (coord (j,e)) (coord (k,f)) (coord (j,p)) := by
  simpa only [shift_apply,sub_self,sub_neg_eq_add,add_comm j i,Equiv.symm_apply_apply]
    using h.shift_core i (coord (i,d)) (coord (j,e)) (coord (k,f)) (coord (j,p))

theorem WeylForm.core_second (a : G) (i j k l : M) :
    (∑ t, S.right R a i t * Z t j (shift coord k (-a)) l) =
      Z i (shift coord j a) k l := by
  have eq := S.core_right R a i j k l
  have w (t : M) : S.middle R a t k =
      if shift coord k (-a) = t then 1 else 0 := by
    change (S.middle R a)ᵀ k t = _
    rw [h.middle_transpose,h.middle]
    rfl
  simp only [w] at eq
  simpa [h.middle] using eq

variable [Fintype G] [Fintype D]

theorem WeylForm.core_zero (j k : G) (d e f p : D) :
    Z (coord (0,d)) (coord (j,e)) (coord (k,f)) (coord (j,p)) =
      β j (-k) * ∑ r, S.phaseAction R coord (-j) d r * S.reducedCore R coord (k-j) r e f p := by
  have eq := h.core_second (-j) (coord (0,d)) (coord (0,e)) (coord (k,f)) (coord (j,p))
  rw [neg_neg,shift_apply,shift_apply,zero_sub,neg_neg,← Equiv.sum_comp coord,
    Fintype.sum_prod_type,Finset.sum_eq_single j] at eq
  · rw [← eq,Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← block_apply coord (S.right R (-j)) 0 j d r,h.right_block,ite_eq_left (add_neg_cancel j).symm,
      Matrix.smul_apply,smul_eq_mul]
    have v := h.core_first j 0 (k-j) r e f p
    rw [add_zero] at v
    unfold reducedCore
    rw [v,show -k = -j + -(k-j) by abel,h.gXg_add']
    ring
  · intro i _ ne
    apply Finset.sum_eq_zero
    intro r _
    rw [← block_apply coord (S.right R (-j)) 0 i d r,h.right_block,ite_eq_right,Matrix.zero_apply,zero_mul]
    exact fun v => ne (sub_eq_zero.mp (by rw [sub_eq_add_neg,← v]))
  · simp

theorem WeylForm.core_block [DecidableEq G] (i j k l : G) (d e f p : D) :
    Z (coord (i,d)) (coord (j,e)) (coord (k,f)) (coord (l,p)) =
      if i + j = l then β (-k) l *
        ∑ r, S.phaseAction R coord (-j) d r * S.reducedCore R coord (k-j) r e f p
      else 0 := by
  split
  · rename_i eq
    subst l
    rw [h.core_first,h.core_zero,← mul_assoc,← h.gXg_add,h.symmetric]
  · rename_i ne
    exact by_contra fun nz => ne (by simpa only [Equiv.symm_apply_apply] using h.core_support nz)

end CatLib.FusionMultiplicity.NearGroup
