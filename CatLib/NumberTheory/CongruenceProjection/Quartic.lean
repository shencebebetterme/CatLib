/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:05:44 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.Joint
public import CatLib.NumberTheory.SmallPrimitiveValues

/-! # A joint bound at characters of order dividing four

For the direction `(2,1)`, group the contributions according to the
five-part of the conductor. The largest contributions in the three
groups are bounded by `2 / √5`, `√(5/15)` and `3 / √17`.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
set_option maxHeartbeats 520000

/-- Rational upper bounds for the joint direction `(2,1)`. -/
def quarticBound (c : ℕ) : ℝ :=
  if c = 5 then 8945/10000 else if 5 ∣ c then 5774/10000 else 7277/10000

variable {c : ℕ} {ξ : ℂ}

private theorem binary_sq (h : ¬ Odd c) : jointNumerator c ξ 2 1 ^ 2 = 4 := by
  norm_num [jointNumerator, h, max_def]

private theorem sign_sq : jointNumerator c (-1) 2 1 ^ 2 = 4 := by
  by_cases h : Odd c
  · rw [jointNumerator, ite_eq_left h, show (2 : ℂ)+(-1)*1 = 1 by norm_num,
      show -(2 : ℂ)/2+(-1)*1 = -2 by norm_num]
    norm_num [max_def]
  · exact binary_sq h

private theorem quartic_sq (odd : Odd c) (four : ξ^4 = 1) (ne : ξ ≠ 1) :
    jointNumerator c ξ 2 1 ^ 2 ≤ 5 := by
  rw [show 4 = 2*2 by rfl, pow_mul] at four
  rcases sq_eq_one_iff.mp four with sq | sq
  · rw [(sq_eq_one_iff.mp sq).resolve_left ne, sign_sq]
    norm_num
  rw [← Complex.I_sq] at sq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with rfl | rfl <;>
    rw [jointNumerator, ite_eq_left odd, show -(2:ℂ)/2 = -1 by norm_num] <;>
    simp only [max_def] <;> split_ifs <;>
    norm_num [Complex.sq_norm, Complex.normSq_apply]

private theorem odd_sq (odd : Odd c) (unit : ‖ξ‖ = 1) :
    jointNumerator c ξ 2 1 ^ 2 ≤ 9 := by
  apply (pow_le_pow_left₀ (jointNumerator_nonneg _ _ _ _) (b := (3:ℝ)) _ 2).trans
  · norm_num
  rw [jointNumerator, ite_eq_left odd, mul_one, show -(2:ℂ)/2 = -1 by norm_num]
  refine max_le (max_le ((norm_add_le _ _).trans ?_) ((norm_add_le _ _).trans ?_)) ?_ <;>
    norm_num [unit]

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (even : χ.Even) (four : ∀ u, (χ.toUnitHom u)^4 = 1)
    (moves : ∃ u, χ.toUnitHom u ≠ 1)
include even four moves

private theorem joint_quartic_sq :
    jointNumerator χ.conductor (χ.primitiveCharacter 2) 2 1 ^ 2 ≤
      χ.conductor * quarticBound χ.conductor ^ 2 := by
  have small (h : χ.conductor < 15) (u) : (χ.toUnitHom u)^2 = 1 := by
    by_contra ne
    exact h.not_ge (fifteen_le_even_quartic_conductor χ even four ⟨u, ne⟩)
  by_cases h₅ : χ.conductor = 5
  · rw [primitive_two_of_conductor_five χ even moves h₅, sign_sq, h₅]
    norm_num [quarticBound]
  have lo : 8 ≤ χ.conductor := by
    by_cases h : χ.conductor < 15
    · exact (five_or_eight_le_even_quadratic_conductor χ even (small h) moves).resolve_left h₅
    · omega
  have uniform (ho : Odd χ.conductor) :
      jointNumerator χ.conductor (χ.primitiveCharacter 2) 2 1 ^ 2 ≤ 9 := by
    apply odd_sq ho
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
      χ.primitiveCharacter.unit_norm_eq_one (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr ho))
  rw [quarticBound, ite_eq_right h₅]
  by_cases div : 5 ∣ χ.conductor
  · rw [ite_eq_left div]
    have nten := conductor_ne_ten χ
    have lc : (15:ℝ) ≤ χ.conductor := by exact_mod_cast (show 15 ≤ χ.conductor by omega)
    by_cases ho : Odd χ.conductor
    · by_cases big : 27 ≤ χ.conductor
      · have b : (27:ℝ) ≤ χ.conductor := by exact_mod_cast big
        linarith only [uniform ho, b]
      obtain ⟨u, e, ne⟩ := even_small_at_two χ even moves (by
        have := Nat.odd_iff.mp ho
        omega)
      rw [e]
      have he : (χ.toUnitHom u : ℂ)^4 = 1 := by
        rw [← Units.val_pow_eq_pow_val, four, Units.val_one]
      have hn : (χ.toUnitHom u : ℂ) ≠ 1 := fun h => ne (Units.ext h)
      linarith only [quartic_sq ho he hn, lc]
    · rw [binary_sq ho]
      linarith only [lc]
  · rw [ite_eq_right div]
    have lc : (8:ℝ) ≤ χ.conductor := by exact_mod_cast lo
    by_cases ho : Odd χ.conductor
    · by_cases big : 17 ≤ χ.conductor
      · have b : (17:ℝ) ≤ χ.conductor := by exact_mod_cast big
        linarith only [uniform ho, b]
      have odd := Nat.odd_iff.mp ho
      obtain ⟨u, e, ne⟩ := even_small_at_two χ even moves (by omega)
      have he : (χ.toUnitHom u : ℂ)^2 = 1 := by
        rw [← Units.val_pow_eq_pow_val, small (by omega), Units.val_one]
      have hn : (χ.toUnitHom u : ℂ) ≠ 1 := fun h => ne (Units.ext h)
      rw [e, (sq_eq_one_iff.mp he).resolve_left hn, sign_sq]
      linarith only [lc]
    · rw [binary_sq ho]
      linarith only [lc]

/-- The normalized numerator is bounded using only the five-part of
the conductor and the special value of conductor five. -/
theorem joint_quartic :
    jointNumerator χ.conductor (χ.primitiveCharacter 2) 2 1 ≤
      Real.sqrt χ.conductor * quarticBound χ.conductor := by
  have b : 0 ≤ quarticBound χ.conductor := by
    unfold quarticBound
    split_ifs <;> norm_num
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact joint_quartic_sq χ even four moves

end CatLib.CongruenceProjection
