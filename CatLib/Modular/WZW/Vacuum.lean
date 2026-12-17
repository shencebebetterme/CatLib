/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:54:30 +08:00
-/
module

public import CatLib.LieTheory.RootSystem.Denominator
public import CatLib.Modular.WZW.Pairing
public import CatLib.Modular.WZW.QuantumDimensions

/-! # Vacuum row of the Kac–Peterson transform

The finite Weyl denominator identity evaluates the vacuum row at every
shifted weight. All factors are nonzero, and the ratio to the vacuum
entry is the positive quantum dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open LieTheory LieTheory.Affine AlternatingFourier Weight
open scoped Classical

variable (t : DynkinType) (k : ℕ)

/-- A shifted weight on the Weyl vector ray gives a product evaluated at
the corresponding multiple of each positive root. -/
theorem normalizedS_ray (d a : Weight t k) (c : ℝ)
    (hd : (d.shifted : Fin t.rank → ℝ) = c • ((vacuum t k).shifted : Fin t.rank → ℝ)) :
    t.normalizedS k d a = weylScale (t.LevelGroup k) t.positiveCount *
      ∏ i, weylQuantumFactor (t.shiftedLevel k) (c * a.rootValue i) := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  let P := t.rootPairing ℝ
  let b := t.base ℝ
  let := Fintype.ofEquiv t.WeylGroup t.weylEquiv.symm.toEquiv
  let ε := (sign P).comp t.weylEquiv.toMonoidHom
  let u := P.toLinearMap.flip a.shifted
  let z := c * (Real.pi : ℂ) / t.shiftedLevel k * Complex.I
  have hs (i) (_ : i ∈ b.support) : ε (RootPairing.weylGroup.ofIdx P i) = -1 := by
    refine Eq.trans ?_ (sign_reflection P i)
    exact congrArg (sign P) (Subtype.ext (t.weylEquiv_reflection i))
  rw [normalizedS_apply]
  congr 1
  refine Eq.trans ?_ ((WeylDenominator.exponential b ε hs u z).trans ?_)
  · symm
    refine Fintype.sum_equiv t.weylEquiv.toEquiv _ _ fun w => ?_
    change ε w * _ = ε w * Complex.exp
      ((t.levelForm.form ((t.weylEquiv w).val d.shifted) a.shifted /
        t.shiftedLevel k : ℝ) * (2 * (Real.pi : ℂ) * Complex.I))
    rw [hd, map_smul (t.weylEquiv w).val, LinearMap.map_smul₂, smul_eq_mul, t.weylEquiv_rho]
    congr 2
    unfold z u
    simp only [LinearMap.flip_apply]
    push_cast
    ring
  · rw [Finset.prod_subtype (p := b.IsPos) (F := t.positiveRootFintype)
      _ (by simp [WeylDenominator.positives])]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h : (u (P.root i) : ℂ) * z =
        (Real.pi * (c * a.rootValue i) / t.shiftedLevel k : ℝ) * Complex.I := by
      change (a.rootValue i : ℂ) * z = _
      unfold z
      push_cast
      ring
    rw [h, weylQuantumFactor, neg_mul]

/-- The normalized vacuum row is the Weyl product at the specialized
parameter of the quantum group. -/
theorem normalizedS_vacuum_product (a : Weight t k) :
    t.normalizedS k (vacuum t k) a =
      weylScale (t.LevelGroup k) t.positiveCount * ∏ i, a.quantumFactor i := by
  simpa only [one_mul, Weight.quantumFactor_eq] using
    t.normalizedS_ray k (vacuum t k) a 1 (one_smul _ _).symm

theorem scale_ne_zero : weylScale (t.LevelGroup k) t.positiveCount ≠ 0 :=
  left_ne_zero_of_mul (left_ne_zero_of_mul
    (show weylScale (t.LevelGroup k) t.positiveCount *
      star (weylScale (t.LevelGroup k) t.positiveCount) * (Fintype.card (t.LevelGroup k) : ℂ) ≠ 0 by
        rw [weylScale_norm]; exact one_ne_zero))

/-- Every vacuum entry is nonzero, so normalized characters are defined
on the entire finite spectrum. -/
theorem normalizedS_vacuum_ne_zero (a : Weight t k) :
    t.normalizedS k (vacuum t k) a ≠ 0 := by
  rw [normalizedS_vacuum_product]
  exact mul_ne_zero (t.scale_ne_zero k) (Finset.prod_ne_zero_iff.mpr
    fun i _ => a.quantumFactor_ne_zero i)

/-- The positive quantum dimension is the normalized first column. -/
theorem normalizedS_qdim (a : Weight t k) :
    t.normalizedS k a (vacuum t k) / t.normalizedS k (vacuum t k) (vacuum t k) =
      (a.qdim : ℂ) := by
  rw [normalizedS_symmetric, normalizedS_vacuum_product, normalizedS_vacuum_product,
    mul_div_mul_left _ _ (t.scale_ne_zero k), a.quantumProduct_eq_qdim]

end CatLib.WZW.DynkinType
