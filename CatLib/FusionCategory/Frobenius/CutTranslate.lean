/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:58:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutGroup

/-! # Moving a block of intervals to the end of a word -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Cuts
open ArtinBraid Intervals Sphere BraidPadding ColoredBraid Boundary
open groupCohomology TwistQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {n : ℕ} (r : ℕ) (w : Fin n → I) (a : GroupOn n)


theorem shift_twist (i d t : ℕ) (h : i+t+d ≤ n) :
    twist (strand n) (i+t) d = rotation n ^ t * twist (strand n) i d * (rotation n ^ t)⁻¹ := by
  let H := strand_artin n
  have hd : i+d ≤ n := by omega
  let f := (MulAut.conj (rotation n ^ t)).toMonoidHom.comp (place H i d hd)
  have hφ : Places (strand n) (i+t) f := by
    intro k
    change rotation n ^ t * place H i d hd (generator d k) * (rotation n ^ t)⁻¹ = _
    rw [placed H i d hd,show i+t+k.val = i+k.val+t by omega,
      strand,strand,dite_eq_left (by omega),dite_eq_left (by omega)]
    rw [rotation_power _ _ (by simp only; omega),mul_inv_cancel_right]
  rw [← hφ.twist_map,← (placed H i d hd).twist_map]
  rfl

theorem shift_loop (i j t : ℕ) (hi : i < j) (hj : j+t ≤ n) :
    loop r w (a * (rotation n ^ t)⁻¹) (i+t) (j+t) = loop r w a i j := by
  apply congrArg (projection r (stabilizer w))
  apply Subtype.ext
  change a * (rotation n ^ t)⁻¹ * (between n (i+t) (j+t)).val * (a * (rotation n ^ t)⁻¹)⁻¹ =
    a * (between n i j).val * a⁻¹
  rw [between_val (by omega) hj,between_val hi (by omega),Nat.add_sub_add_right,
    shift_twist _ _ _ (by omega)]
  group

end CatLib.Frobenius.Disk.Cuts
