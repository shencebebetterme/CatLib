/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:31:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSimultaneousBoundary

/-! # Four products of reflections at the packet dimension threshold -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest.FourReflections
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "V" => Fin 4 → ℂ

def unitVec (i : Fin 4) : V := fun j => if i = j then 1 else 0

def motion (i : Fin 4) : End ℂ (Fin 4 → ℂ) where
  toFun x j := x j - 2 * x i * unitVec i j + x i - (∑ k, x k) / 2
  map_add' x y := by
    ext j
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    ring
  map_smul' a x := by
    ext j
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    ring

theorem motion_eval (x : V) (i j : Fin 4) :
    motion i x j = x j - 2 * x i * unitVec i j + x i - (∑ k, x k) / 2 := rfl

theorem motion_sum (x : V) (i : Fin 4) :
    ∑ j, motion i x j = 2 * x i - ∑ j, x j := by
  simp only [motion_eval,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  simp [unitVec]
  ring

theorem motion_diag (x : V) (i : Fin 4) : motion i x i = -(∑ j, x j) / 2 := by
  rw [motion_eval]
  simp [unitVec]
  ring

theorem motion_square (x : V) (i j : Fin 4) :
    motion i (motion i x) j = x j - 2 * x i * unitVec i j +
      (∑ k, x k) * unitVec i j - (∑ k, x k) / 2 := by
  rw [motion_eval,motion_diag,motion_sum,motion_eval]
  ring

theorem motion_cube (i : Fin 4) : motion i ^ 3 = 1 := by
  apply LinearMap.ext
  intro x
  funext j
  change motion i (motion i (motion i x)) j = x j
  rw [motion_square,motion_diag,motion_sum,motion_eval]
  ring

theorem change_signs (x : V) (i j : Fin 4) (ne : i ≠ j) :
    motion i (motion i (motion j x)) =
      x - (2 * x i) • unitVec i - (2 * x j) • unitVec j := by
  ext k
  rw [motion_square,motion_sum,motion_eval,motion_eval]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have e : unitVec j i = 0 := ite_eq_right ne.symm
  rw [e]
  ring

end CatLib.Frobenius.External.Chord.PacketTest.FourReflections
