/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:11:57 +08:00
-/
module

public import CatLib.Classification.RankFive.RepS4.TensorPhase
public import CatLib.FusionCategory.FSymbol.Restrict
public import CatLib.FusionCategory.FSymbol.Balancing
import Mathlib.Tactic.LinearCombination

/-! # The associator sign is the square of the triplet crossing

The vacuum channel of the hexagon determines the crossing at the
unit. Subtracting the diagonal equations for the unit and the triplet
eliminates both mixed crossings. The remaining quadratic has a
double root fixed by the associator.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepS4
open FSymbol FSymbol.Five

set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
variable {P : Data} (p : Fixed P)
include p

private theorem block :
    P.val 333033 = 1 ∧ P.val 333300 = 1/3 ∧ P.val 333302 = 2/3 ∧
    P.val 333303 = 1 ∧ P.val 333304 = 4/3 ∧ P.val 333320 = 1/3 ∧
    P.val 333323 = -1/2 ∧ P.val 333330 = 1/3 ∧ P.val 333332 = -1/3 ∧
    P.val 333334 = -4 * P.val 333333 / 3 ∧ P.val 333340 = 1/4 ∧
    P.val 333343 = -3 * P.val 333333 / 4 := by
  rw [Partial.value p (i:=333033) (A:=[(12,0,0)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=333300) (A:=[(-16,0,2),(8,0,0)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=333302) (A:=[(-32,0,2),(16,0,0)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=333303) (A:=[(12,0,0)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=333304) (A:=[(16,0,0)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=333320) (A:=[(-16,0,2),(8,0,0)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=333323) (A:=[(-6,0,0)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=333330) (A:=[(-16,0,2),(8,0,0)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=333332) (A:=[(-8,0,0),(16,0,2)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=333334) (A:=[(-16,0,1)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=333340) (A:=[(-12,0,2),(6,0,0)]) (by decide +kernel) (by decide +kernel),
      Partial.value p (i:=333343) (A:=[(-9,0,1)]) (by decide +kernel) (by decide +kernel)]
  norm_num [LaurentTable.eval,LaurentTable.weight,p.diagonal_sq]
  constructor <;> ring

theorem Fixed.crossing_square (R : Label → Label → Label → ℂ)
    (hex : HexagonForward P.F R) (unit : R 3 0 3 = 1) :
    R 3 3 3 ^ 2 = 2 * P.val 333333 := by
  obtain ⟨h,e₀₀,e₀₂,e₀₃,e₀₄,e₂₀,e₂₃,e₃₀,e₃₂,e₃₄,e₄₀,e₄₃⟩ := block p
  have v := hex 3 3 3 0 3 3
  rw [Fin.sum_univ_five] at v
  simp only [← P.val_tag] at v
  change P.val 0 * R 3 0 0 * P.val 0 +
    P.val 0 * R 3 1 0 * P.val 0 +
    P.val 0 * R 3 2 0 * P.val 0 +
    P.val 333033 * R 3 3 0 * P.val 333033 +
    P.val 0 * R 3 4 0 * P.val 0 =
      R 3 3 3 * P.val 333033 * R 3 3 3 at v
  simp only [P.val_zero,h,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one] at v
  have a := hex 3 3 3 3 0 0
  rw [Fin.sum_univ_five] at a
  simp only [← P.val_tag] at a
  change P.val 333300 * R 3 0 3 * P.val 333300 +
    P.val 0 * R 3 1 3 * P.val 0 +
    P.val 333302 * R 3 2 3 * P.val 333320 +
    P.val 333303 * R 3 3 3 * P.val 333330 +
    P.val 333304 * R 3 4 3 * P.val 333340 =
      R 3 3 0 * P.val 333300 * R 3 3 0 at a
  have b := hex 3 3 3 3 3 3
  rw [Fin.sum_univ_five] at b
  simp only [← P.val_tag] at b
  change P.val 333330 * R 3 0 3 * P.val 333303 +
    P.val 0 * R 3 1 3 * P.val 0 +
    P.val 333332 * R 3 2 3 * P.val 333323 +
    P.val 333333 * R 3 3 3 * P.val 333333 +
    P.val 333334 * R 3 4 3 * P.val 333343 =
      R 3 3 3 * P.val 333333 * R 3 3 3 at b
  rw [e₀₀,e₀₂,e₀₃,e₀₄,e₂₀,e₃₀,e₄₀,P.val_zero,unit,v] at a
  rw [e₃₀,e₀₃,e₃₂,e₂₃,e₃₄,e₄₃,P.val_zero,unit] at b
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linear_combination 4*b - 3*a + 4*(1 - R 3 3 3 - R 3 4 3)*p.diagonal_sq

end CatLib.RankFive.RepS4
