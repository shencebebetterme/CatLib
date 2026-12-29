/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:53:14 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.Joint
public import CatLib.NumberTheory.SmallRealConductors

/-! # Real consequences of the joint estimate

The simultaneous inequalities for a quadratic character, including the
direction `(4,1)` at conductor five from Palcoux, *Grothendieck rings of
rank 5*, §10 (10.2). We keep the two Fourier coefficients complex and
bound their real parts.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
  {X Y : ℂ}
  (joint : ∀ l m : ℂ, Real.sqrt χ.conductor * ‖l * X + m * Y‖ ≤
    jointNumerator χ.conductor (χ.primitiveCharacter 2) l m)

include joint in
theorem joint_real (a b : ℝ) :
    |a * X.re + b * Y.re| ≤
      jointNumerator χ.conductor (χ.primitiveCharacter 2) a b / Real.sqrt χ.conductor := by
  have h := Complex.abs_re_le_norm ((a:ℂ)*X + (b:ℂ)*Y)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at h
  refine h.trans ((le_div_iff₀ ?_).mpr ?_)
  · exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
  · rw [mul_comm]; exact joint _ _

include joint in
theorem joint_norm_sq : ‖X‖^2 ≤ 1 / (χ.conductor:ℝ) := by
  have h := joint 1 0
  have h1 : jointNumerator χ.conductor (χ.primitiveCharacter 2) 1 0 = 1 := by
    unfold jointNumerator
    split <;> norm_num [norm_div, max_def]
  rw [h1, one_mul, zero_mul, add_zero] at h
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_pow, mul_comm] at hs
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))).mpr hs

include joint in
theorem joint_quadratic (even : χ.Even) (quad : ∀ u, (χ.toUnitHom u)^2 = 1)
    (moves : ∃ u, χ.toUnitHom u ≠ 1) :
    let c := χ.conductor
    (c = 5 ∨ 8 ≤ c) ∧
    X.re ^ 2 ≤ 1 / c ∧
    (Odd c → |Y.re| ≤ 1 / Real.sqrt c) ∧
    (Even c → 2*|X.re| + |Y.re| ≤ 2 / Real.sqrt c) ∧
    (c = 5 → |4*X.re + Y.re| ≤ 3 / Real.sqrt 5) := by
  refine ⟨five_or_eight_le_even_quadratic_conductor χ even quad moves, ?_, ?_, ?_, ?_⟩
  · rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm X) 2).trans (joint_norm_sq χ joint)
  · intro odd
    have hn : ‖χ.primitiveCharacter 2‖ = 1 := by
      simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
        χ.primitiveCharacter.unit_norm_eq_one (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr odd))
    simpa [jointNumerator, odd, hn] using joint_real χ joint 0 1
  · intro ev
    have notOdd := Nat.not_odd_iff_even.mpr ev
    have p : |2 * X.re + Y.re| ≤ 2 / Real.sqrt χ.conductor := by
      simpa [jointNumerator, notOdd] using joint_real χ joint 2 1
    have n : |-2 * X.re + Y.re| ≤ 2 / Real.sqrt χ.conductor := by
      simpa [jointNumerator, notOdd] using joint_real χ joint (-2) 1
    rcases abs_le.mp p with ⟨p₁,p₂⟩
    rcases abs_le.mp n with ⟨n₁,n₂⟩
    rw [abs_eq_max_neg, abs_eq_max_neg]
    simp only [max_def]
    split_ifs <;> linarith only [p₁,p₂,n₁,n₂]
  · intro h
    have z := joint_real χ joint 4 1
    rw [primitive_two_of_conductor_five χ even moves h, h] at z
    have h5 : jointNumerator 5 (-1) 4 1 = 3 := by
      rw [jointNumerator, ite_eq_left (by decide : Odd 5),
        show (4:ℂ) + -1 * 1 = 3 by norm_num, show -(4:ℂ) / 2 + -1 * 1 = -3 by norm_num]
      norm_num [max_def]
    norm_num [h5] at z
    exact z

end CatLib.CongruenceProjection
