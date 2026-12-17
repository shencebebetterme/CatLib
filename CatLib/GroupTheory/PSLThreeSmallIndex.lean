/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:50:22 +08:00
-/
module

public import CatLib.GroupTheory.SolvableIndex
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import CatLib.GroupTheory.SolvablePrimeDegree
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! # The solvable-index obstruction for PSL(3,3)

Any subgroup of 2-power index has order divisible by 351. On the other
hand, the faithful permutation action on the 13 points of the projective
plane would bound the order of such a subgroup by 156 if it were solvable.
-/

public section

namespace CatLib.PSLPrime

open Matrix Subgroup
open scoped MatrixGroups

variable {F : Type*} [Field F] [Finite F]

/-- The odd part of the special linear group order survives the
central quotient since the multiplicative group has order two. -/
private theorem psl33_odd_part (hq : Nat.card F = 3) :
    351 ∣ Nat.card PSL(3, F) := by
  have card : Nat.card SL(3, F) = 5616 := by
    let := Fintype.ofFinite F
    rw [card_SL_field, ← Nat.card_eq_fintype_card, hq]
    decide
  have center_dvd : Nat.card (center SL(3, F)) ∣ 2 := by
    have h : Nat.card (center SL(3, F)) ∣ Nat.card Fˣ := by
      rw [Nat.card_congr (SpecialLinearGroup.center_equiv_rootsOfUnity
        (n := Fin 3) (R := F)).toEquiv]
      exact card_subgroup_dvd_card _
    rwa [Nat.card_units, hq] at h
  have cop := (show Nat.Coprime 351 2 by decide).of_dvd_right center_dvd
  have d : 351 ∣ Nat.card SL(3, F) := by rw [card]; decide
  rw [card_eq_card_quotient_mul_card_subgroup (center SL(3, F))] at d
  exact cop.dvd_mul_right.mp d

/-- There is no solvable subgroup of 2-power index in PSL(3,3). -/
theorem psl33_index (hq : Nat.card F = 3) : SatisfiesCp PSL(3, F) 2 := by
  intro J sol n idx
  have large : 351 ∣ Nat.card J := by
    have d := psl33_odd_part hq
    rw [← J.index_mul_card, idx] at d
    exact ((show Nat.Coprime 351 2 by decide).pow_right n).dvd_mul_left.mp d
  let X := Projectivization F (Fin 3 → F)
  have degree : Nat.card X = 13 := by
    rw [Projectivization.card_of_finrank F (Fin 3 → F)
      (by simp : Module.finrank F (Fin 3 → F) = 3), hq]
    decide
  have bound := card_le_of_solvable_prime_degree J X (by rw [degree]; decide)
    (by rw [degree]; exact dvd_trans (by decide : 13 ∣ 351) large)
  rw [degree] at bound
  have := Nat.le_of_dvd Nat.card_pos large
  omega

end CatLib.PSLPrime
