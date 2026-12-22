/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:48:46 +08:00
-/
module

public import CatLib.GroupTheory.GeneralizedDihedral
public import CatLib.GroupTheory.Dihedral.Rotations

/-! # Generalized dihedral groups on finite cyclic groups -/

@[expose] public section
noncomputable section
namespace CatLib.Dihedral
open DihedralGroup
open scoped Classical
variable {n : ℕ} [NeZero n]
local notation "D" => DihedralGroup n

theorem cyclic :
    Nonempty (GeneralizedDihedral (Multiplicative (ZMod n)) ≃* (D)) := by
  have idx : (rotations n).index = 2 := by
    apply Nat.eq_of_mul_eq_mul_right (NeZero.pos n)
    exact (congrArg ((rotations n).index * ·) card_rotations.symm).trans
      ((rotations n).index_mul_card.trans nat_card)
  refine GeneralizedDihedral.exists_iso idx
    (mulEquivOfCyclicCardEq ((Nat.card_zmod n).trans card_rotations.symm)) ?_
  rintro (i|i) out
  · exact (out (mem_rotations i)).elim
  rw [sq,sr_mul_self]

end CatLib.Dihedral