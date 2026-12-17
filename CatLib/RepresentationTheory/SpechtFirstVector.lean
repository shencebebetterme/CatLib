/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:44:03 +08:00
-/
module

public import CatLib.RepresentationTheory.SpechtBottomRows
public import CatLib.RepresentationTheory.SpechtBottomVector

/-! # A simultaneous constituent at the first possible tensor degree

If the simultaneous projector vanished, replacing the color projector
by the symmetrizer in reverse order would still give zero. On the
bottom word the latter reduces to the nonzero Young symmetrizer of
the tail, a contradiction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open Equiv
open scoped MonoidAlgebra Classical
variable (k : Type) [Field k] [CharZero k] {n : ℕ} (p : Nat.Partition n)
local notation "T" => tableau p
local notation "U" => tableau (tail p)
local notation "ρ" => colors k n (depth p)
local notation "π" => places k n (depth p)
local notation "R" => Tableau.rowSum k (tableau p)
local notation "C" => Tableau.columnSum k (tableau p)
local notation "B" => bottomMap p k
local notation "e" => projector k (tail p)

theorem reverse_factor :
    (R) * projector k p * (C) = (R) * (C) := by
  change (R) * (((T).normalize k).choose • ((C) * (R))) * (C) = _
  rw [mul_smul_comm,smul_mul_assoc]
  simpa only [mul_assoc] using normalize_reverse k (T)

theorem joint_ne_zero_tail : joint k p (tail p) ≠ 0 := by
  intro h
  have rev : (π) (e) * ((ρ) (R) * (ρ) (C)) = 0 := by
    rw [joint] at h
    rw [← map_mul,← reverse_factor k p,map_mul,map_mul,← mul_assoc,← mul_assoc,
      ← actions_commute,mul_assoc (ρ (R)),← actions_commute _ (e),h,mul_zero,zero_mul]
  let v := bottomVector k p
  let w := (ρ) (C) v
  have z : (e) * (B) ((ρ) (R) w) = 0 := by
    rw [← bottomMap_places]
    change (B) (((π) (e) * ((ρ) (R) * (ρ) (C))) v) = 0
    rw [rev,LinearMap.zero_apply,map_zero]
  have eq := congrArg ((e) * ·) ((rows_right p k w).symm.trans (rows_left p k w))
  rw [mul_smul_comm,z,smul_zero,mul_smul_comm] at eq
  have hw : (B) w = (U).columnSum k := bottomVector_column k p
  rw [hw,← Tableau.young,projector_young] at eq
  exact (smul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') ((U).young_ne_zero k)) eq.symm

end CatLib.Specht
