/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:56:29 +08:00
-/
module

public import CatLib.Modular.WZW.Vacuum

/-! # The character of the Weyl vector on the finite spectrum

At `λ = ρ` the shifted weight is `2ρ`. The ratio of two Weyl products
collapses to a product of cosines, including where the numerator vanishes.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open Weight Real
open scoped Classical

private theorem factor_double (κ x : ℝ) :
    weylQuantumFactor κ (2 * x) =
      (2 * (cos (π * x / κ) : ℂ)) * weylQuantumFactor κ x := by
  let θ := π * x / κ
  have h : (2 : ℂ) * cos θ =
      Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, ← Complex.cos_sub_sin_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [weylQuantumFactor, weylQuantumFactor, show π * (2 * x) / κ = θ + θ by unfold θ; ring]
  rw [h, Complex.ofReal_add, neg_add, add_mul, add_mul, Complex.exp_add, Complex.exp_add]
  ring

variable (t : DynkinType) (k : ℕ)

/-- Character at the weight with all Dynkin labels one, when integrable. -/
theorem normalizedS_double (d a : Weight t k) (hd : ∀ i, d.val i = 1) :
    t.normalizedS k d a / t.normalizedS k (vacuum t k) a =
      ∏ i : t.PositiveRoot, ((2 : ℂ) * (Real.cos (Real.pi * a.rootValue i / t.shiftedLevel k) : ℂ)) := by
  have e : d.shifted = (vacuum t k).shifted + (vacuum t k).shifted := by
    apply t.dynkinCoordinates.injective
    funext i
    apply Int.cast_injective (α := ℝ)
    rw [dynkinCoordinates_apply, dynkinCoordinates_apply, Submodule.coe_add,
      LinearMap.map_add₂, ← dynkinCoordinates_apply, ← dynkinCoordinates_apply]
    rw [coordinates_shifted, coordinates_shifted, hd]
    norm_num [vacuum]
  have e' : (d.shifted : Fin t.rank → ℝ) =
      (2 : ℝ) • ((vacuum t k).shifted : Fin t.rank → ℝ) := by
    rw [e, two_smul]; rfl
  apply (div_eq_iff (t.normalizedS_vacuum_ne_zero k a)).mpr
  rw [t.normalizedS_ray k d a 2 e', normalizedS_vacuum_product]
  simp_rw [factor_double, Weight.quantumFactor_eq, Finset.prod_mul_distrib]
  ring

end CatLib.WZW.DynkinType
