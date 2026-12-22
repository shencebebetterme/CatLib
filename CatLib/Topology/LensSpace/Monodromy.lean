/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:41:28 +08:00
-/
module

public import CatLib.Topology.LensSpace.Region

/-! # The attaching permutation at the vertex of the core circle -/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace.Geometry
open Metric Set Topology
open scoped Classical


open Real
variable (n : ℕ) [NeZero n]

/-- Where a lift beginning at sheet i ends in the original fiber. -/
def endpoint (i : Fin n) : Fin n :=
  (lifts n 0).symm ⟨rim (arc n 1 i),by
    rw [face_rim,arc_power,mul_one,mul_zero,Circle.exp_two_pi,Circle.exp_zero]⟩

theorem monodromy (i : Fin n) : endpoint n i = finRotate n i := by
  apply (lifts n 0).injective
  rw [endpoint,Equiv.apply_symm_apply]
  apply Subtype.ext
  exact congrArg rim (arc_cycle n i)

def shift (n : ℕ) [NeZero n] : ℕ := (endpoint n 0).val

theorem shift_eq (m : ℕ) : shift (m+2) = 1 := by
  rw [shift,monodromy,finRotate_apply_zero]
  rfl

/-- One passage around the loop visits every boundary sheet. -/
theorem complete_cycle (i : Fin n) :
    (endpoint n)^[i.val] 0 = i := by
  obtain ⟨k,hk⟩ := i
  induction k with
  | zero => rfl
  | succ k ih =>
    change (endpoint n)^[k+1] 0 = _
    rw [Function.iterate_succ_apply',ih (by omega),monodromy,finRotate_apply]
    apply Fin.ext
    simp [Fin.val_add,Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (show 1 < n by omega)]

end CatLib.LensSpace.Geometry
