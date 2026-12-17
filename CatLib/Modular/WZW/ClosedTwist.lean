/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:06:44 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeIsolation

/-! # Conformal twists and real dimensions on the closed alcove

The label may be on the first affine wall. The denominator of the
conformal exponent still uses the level of the tensor category.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
set_option backward.isDefEq.respectTransparency false

variable {t : DynkinType} {k : ℕ}

/-- The twist at level `k` extended to the first affine wall. -/
def closedTwist (k : ℕ) (x : Weight t (k+1)) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (x.casimir : ℂ) / ((k : ℂ) + t.dualCoxeter))

@[simp] theorem closedTwist_closedLabel (a : Weight t k) :
    closedTwist k (closedLabel a) = a.twist := rfl

theorem closedTwist_ne_zero (k : ℕ) (x : Weight t (k+1)) : closedTwist k x ≠ 0 :=
  Complex.exp_ne_zero _

theorem star_closedTwist (k : ℕ) (x : Weight t (k+1)) :
    star (closedTwist k x) = (closedTwist k x)⁻¹ := by
  rw [closedTwist, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  simp [neg_div]

theorem star_twist (a : Weight t k) : star a.twist = a.twist⁻¹ :=
  star_closedTwist k (closedLabel a)

theorem closedTwist_eq_phases (k : ℕ) (x : Weight t (k+1)) :
    closedTwist k x = t.pivotPhase k x.integralLabel *
      t.cartanPhase k x.integralLabel x.integralLabel := by
  rw [closedTwist, Weight.casimir, map_add, map_smul, smul_eq_mul,
    t.levelForm.symmetric.eq x.vector.val t.weylVector.val, pivotPhase,
    cartanPhase, ← Complex.exp_add]
  unfold Weight.vector Weight.integralLabel shiftedLevel
  congr 1
  push_cast
  ring

/-- A Weyl reflection of the evaluation point from ρ to −ρ conjugates
every summand of the character evaluated at the vacuum. -/
theorem star_probeValue_zero (X : t.TypeOneModules k) :
    star (t.probeValue k X 0) = t.probeValue k X 0 := by
  let := X.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ X.obj.obj.V)
  let w := t.longest
  rw [t.probeValue_eq, star_sum, ← t.sum_onLattice k X.obj X.property w⁻¹ (t.probePhase k 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let μ := t.dynkinCoordinates.symm (X.obj.p.degree i)
  have he : t.levelForm.form t.weylVector (t.onLattice w⁻¹ μ) =
      -t.levelForm.form t.weylVector μ := by
    rw [← t.levelForm.invariant w t.weylVector (t.onLattice w⁻¹ μ),
      show w.val (t.onLattice w⁻¹ μ) = μ.val by
        change (t.onLattice (w*w⁻¹) μ).val = μ.val
        rw [mul_inv_cancel, onLattice_one],
      show w.val t.weylVector = -t.weylVector.val from t.longest_weylVector]
    simp
  let z := 2 * (Real.pi : ℂ) * Complex.I
  change star (Complex.exp ((t.levelForm.form (t.shiftWeight 0) μ / t.shiftedLevel k : ℝ) * z)) =
    Complex.exp ((t.levelForm.form (t.shiftWeight 0) (t.onLattice w⁻¹ μ) /
      t.shiftedLevel k : ℝ) * z)
  rw [show t.shiftWeight 0 = t.weylVector from Weight.shifted_vacuum t k,
    he, Complex.star_def, ← Complex.exp_conj]
  unfold z
  simp [neg_div, map_ofNat]

end CatLib.WZW.DynkinType
