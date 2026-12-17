/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:03:28 +08:00
-/
module

public import CatLib.Modular.WZW.ModularRelation

/-! # Finite order of the WZW twists

The square of the Gaussian is the diagonal of the level bicharacter.
Thus twice the order of the finite level group is a common period for
the Gaussian, the vacuum-normalized twists, and the twist matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open AlternatingFourier
variable (t : DynkinType) (k : ℕ)

theorem gaussian_sq (x : t.LevelGroup k) :
    t.gaussian k x ^ 2 =
      levelBicharacter t.levelForm.form t.levelForm.symmetric t.levelForm.lattice
        (t.shiftedLevel k) x x := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    change t.gaussian k (Submodule.Quotient.mk x) ^ 2 =
      Complex.exp ((t.levelForm.form x x / t.shiftedLevel k : ℝ) * (2 * (Real.pi : ℂ) * Complex.I))
    rw [gaussian_mk, sq, ← Complex.exp_add]
    congr 1
    ring

theorem gaussian_pow (x : t.LevelGroup k) :
    t.gaussian k x ^ (2 * Fintype.card (t.LevelGroup k)) = 1 := by
  rw [pow_mul, gaussian_sq, ← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero,
    AddChar.map_zero_eq_one]

/-- All conformal twists are roots of unity with a common explicit exponent. -/
theorem twist_pow (a : Weight t k) :
    a.twist ^ (2 * Fintype.card (t.LevelGroup k)) = 1 := by
  have h := t.gaussian_pow k (Submodule.Quotient.mk a.shifted)
  rwa [t.gaussian_shifted, mul_pow, t.gaussian_pow, mul_one] at h

theorem twistMatrix_pow :
    t.twistMatrix k ^ (2 * Fintype.card (t.LevelGroup k)) = 1 := by
  rw [twistMatrix, Matrix.diagonal_pow, ← Matrix.diagonal_one']
  exact congrArg Matrix.diagonal (funext (t.twist_pow k))

theorem inverseTwist_pow :
    t.inverseTwist k ^ (2 * Fintype.card (t.LevelGroup k)) = 1 := by
  rw [inverseTwist, Matrix.diagonal_pow, ← Matrix.diagonal_one']
  apply congrArg Matrix.diagonal
  funext a
  rw [Pi.pow_apply, inv_pow, t.twist_pow, inv_one]
  rfl

end CatLib.WZW.DynkinType
