/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:20:08 +08:00
-/
module

public import CatLib.ModularFunctor.CyclicPresentation
public import CatLib.LinearAlgebra.IntegralForm.ParityRank

/-! # The level-three surgery sum

The cyclic category with two simple objects and twist `i` gives the
level-three Kirby–Melvin sum on a symmetric presentation matrix.
The signature correction is an eighth root of unity. The parity kernel
determines vanishing and the modulus.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor.CyclicSurgery

open Complex Matrix IntegralForm

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Matrix ι ι ℤ}
    {G : Type*} [AddCommGroup G] {φ : (ι → ℤ) →+ G}

/-- Express the categorical surgery scalar at an arbitrary cyclic level
in terms of the quadratic sum and the argument of the positive Gauss factor. -/
theorem normalizedScalar_of_exp {N : ℕ} [NeZero N] {q : ℂ}
    (hq : IsPrimitiveRoot q (if Odd N then N else 2 * N)) (ha : A.IsSymm)
    {z : ℂ} (hz : quadraticGaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) =
      (Real.sqrt N : ℂ) * cexp z) :
    normalizedScalar hq A = ((Real.sqrt N : ℂ) ^ Fintype.card ι)⁻¹ *
      cexp (-(z * (A.map (Int.cast : ℤ → ℝ)).signature)) * quadraticGaussSum N q A := by
  have hd : (Real.sqrt N : ℂ) ≠ 0 := (dimRoot N).ne_zero
  let a : ℂˣ := Units.mk0 (cexp z) (exp_ne_zero _)
  have hs : (dimRoot N : ℂ) ^ 2 = N := by
    rw [dimRoot, Units.val_mk0, ← ofReal_pow, Real.sq_sqrt (by positivity), ofReal_natCast]
  have hγ : (a : ℂ) = quadraticGaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) / (dimRoot N : ℂ) := by
    rw [hz]
    change cexp z = (Real.sqrt N : ℂ) * cexp z / (Real.sqrt N : ℂ)
    rw [mul_div_cancel_left₀ _ hd]
  have h := linkingGaussSum_eq_surgeryScalar hq (dimRoot N) a hs hγ A
  rw [linkingGaussSum_of_presentation hq ha (presents_integralCokernel A),
    (presents_integralCokernel A).finrank_eq_nullity ha] at h
  refine (mul_left_cancel₀ (pow_ne_zero _ hd) h).trans ?_
  rw [surgeryScalar, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, dimRoot, Units.val_mk0,
    show (a : ℂ) = cexp z from rfl,
    ← exp_int_mul, Int.cast_neg, neg_mul, mul_comm _ z,
    zpow_sub₀ hd, zpow_one, _root_.zpow_neg, zpow_natCast]
  field_simp

/-- The phase parameter at level three. -/
theorem levelThreeRoot : IsPrimitiveRoot I (if Odd 2 then 2 else 2 * 2 : ℕ) := by
  simpa [show ¬Odd 2 by decide] using isPrimitiveRoot_I

/-- The one-component Gauss factor is `1 + i`. -/
theorem quadraticGaussSum_two_I :
    quadraticGaussSum 2 I (1 : Matrix (Fin 1) (Fin 1) ℤ) =
      (Real.sqrt 2 : ℂ) * cexp (Real.pi * I / 4) := by
  rw [quadraticGaussSum_one_eq]
  change (∑ y : Fin 2, I ^ (1 * (y.val : ℤ) ^ 2)) = _
  rw [Fin.sum_univ_two, show (Real.pi : ℂ) * I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * I by
    push_cast; ring, exp_mul_I, ← ofReal_sin, ← ofReal_cos, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num), ofReal_ofNat]
  norm_num
  linear_combination -(1 + I) / 2 * h

/-- The normalized signature-weighted binary sum. -/
theorem levelThree_eq (ha : A.IsSymm) :
    normalizedScalar (N := 2) levelThreeRoot A =
      ((Real.sqrt 2 : ℂ) ^ Fintype.card ι)⁻¹ *
        cexp (-(Real.pi * I / 4 * (A.map (Int.cast : ℤ → ℝ)).signature)) *
        quadraticGaussSum 2 I A := by
  apply normalizedScalar_of_exp (N := 2) levelThreeRoot ha (z := Real.pi * I / 4)
  simpa using quadraticGaussSum_two_I

private theorem levelThree_eq_zero_iff_sum (ha : A.IsSymm) :
    normalizedScalar (N := 2) levelThreeRoot A = 0 ↔ quadraticGaussSum 2 I A = 0 := by
  rw [levelThree_eq ha, mul_eq_zero]
  simp [exp_ne_zero]

/-- An integral test for vanishing, including singular presentations. -/
theorem levelThree_eq_zero_iff (ha : A.IsSymm) :
    normalizedScalar (N := 2) levelThreeRoot A = 0 ↔
      ∃ y : ι → ℤ, (∀ i, (2 : ℤ) ∣ (A *ᵥ y) i) ∧ ¬ (4 : ℤ) ∣ y ⬝ᵥ (A *ᵥ y) := by
  rw [levelThree_eq_zero_iff_sum ha, sum_parityWeight_eq_zero_iff ha, exists_parityForm_ne_one_iff ha]

/-- Every nonzero value is an eighth root of unity times one factor of
`√2` per independent character of the group into `ℤ/2`. -/
theorem levelThree_nonzero (ha : A.IsSymm) (h : A.Presents φ)
    (hn : normalizedScalar (N := 2) levelThreeRoot A ≠ 0) :
    ∃ ω : ℂ, ω ^ 8 = 1 ∧ normalizedScalar (N := 2) levelThreeRoot A =
      ω * (Real.sqrt 2 : ℂ) ^ Module.finrank (ZMod 2) (G →+ ZMod 2) := by
  obtain ⟨w, hw, he⟩ := exists_sum_parityWeight_eq ha (mt (levelThree_eq_zero_iff_sum ha).mpr hn)
  let s := (A.map (Int.cast : ℤ → ℝ)).signature
  refine ⟨cexp (-(Real.pi * I / 4 * s)) * w, ?_, ?_⟩
  · rw [mul_pow, hw, mul_one, ← exp_nat_mul, show ((8 : ℕ) : ℂ) * -(Real.pi * I / 4 * s) =
      ((-s : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring, exp_int_mul_two_pi_mul_I]
  · rw [levelThree_eq ha, he, pow_add, finrank_addMonoidHom_zmod_two ha h]
    have hd : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
    dsimp [s]
    field_simp

end CatLib.ModularFunctor.CyclicSurgery
