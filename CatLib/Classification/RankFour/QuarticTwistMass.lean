/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:27:17 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuarticTwistAtoms

/-! # Separate lower bounds on the quartic twist atoms at one and minus one -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter SelfDualSphericalization Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) [Fintype (SimpleClass (Cover sd))]
    [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]

/-- In each Galois conjugate of the probability measure, the twelve forced
positive twists have mass at least `(2u+v)/4` and the four forced negative
twists have mass at least `v/4`. -/
theorem quartic_twist_mass (e : Fin 4 ≃ SimpleClass C)
    (degree : Module.finrank ℚ (IntermediateField.adjoin ℚ {(fusionGlobalFPDim (C := C) ℂ : ℂ)})=4)
    (ns : ¬AdmitsSphericalStructure C) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    let p := coverPivotal sd
    let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
    let u := (reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))).re
    let v := (reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re
    (2*u+v)/4 ≤ (∑ b, if σ (twistScalar ℂ r b)=1 then (σ (centerWeight p b)).re else 0) ∧
    v/4 ≤ ∑ b, if σ (twistScalar ℂ r b) = -1 then (σ (centerWeight p b)).re else 0 := by
  intro p r u v
  let D := (fusionGlobalFPDim (C := C) ℂ : ℂ)
  let E := signedSquaredDimension sd
  let U := reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))
  let V := reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))
  obtain ⟨τ,_,distinct,ordinary,signed,_⟩ := quartic_casimir_spectra sd e degree ns
  have dn : D ≠ 0 := by dsimp only [D]; exact_mod_cast (fusionGlobalFPDim_pos (C := C)).ne'
  have en : E ≠ 0 := by
    intro h
    have pos := (conjugate_signed_dimension_bounds sd (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) ns).2.1
    change 0 < E.re at pos
    simp [h] at pos
  have fixed (t : SignedTensor) : σ (reciprocalSquareMoment (tensorCasimirPolynomial t)) =
      reciprocalSquareMoment (tensorCasimirPolynomial t) := by
    obtain ⟨q,h⟩ := tensorCasimirMoment_rational t
    rw [h,map_ratCast]
  have scaled (d H : ℂ) (eq : ∑ i, (τ i d)⁻¹^2 = H) (fix : σ H=H) :
      ∑ i, (σ ((2*τ i d)⁻¹^2)).re = H.re/4 := by
    have single (x : ℂ) : (2*x)⁻¹^2 = x⁻¹^2/4 := by rw [mul_inv_rev,mul_pow]; ring
    simp_rw [single]
    rw [←Complex.re_sum,←map_sum,←Finset.sum_div,eq,map_div₀,map_ofNat,fix,Complex.div_ofNat_re]
  have usum : ∑ i, (σ ((2*τ i D)⁻¹^2)).re = u/4 := by
    apply scaled D U _ (fixed _)
    rw [show U = _ from congrArg reciprocalSquareMoment ordinary,
      reciprocalSquareMoment_roots _ (fun i => (_root_.map_ne_zero _).mpr dn)]
  have vsum : ∑ i, (σ ((2*τ i E)⁻¹^2)).re = v/4 := by
    apply scaled E V _ (fixed _)
    rw [show V = _ from congrArg reciprocalSquareMoment signed,
      reciprocalSquareMoment_roots _ (fun i => (_root_.map_ne_zero _).mpr en)]
  obtain ⟨plus,minus⟩ := perron_twist_mass sd τ distinct σ
  change 2*(∑ i, (σ ((2*τ i D)⁻¹^2)).re)+(∑ i, (σ ((2*τ i E)⁻¹^2)).re) ≤ _ at plus
  change (∑ i, (σ ((2*τ i E)⁻¹^2)).re) ≤ _ at minus
  rw [usum,vsum] at plus
  rw [vsum] at minus
  exact ⟨by linarith only [plus],minus⟩

end CatLib.RankFour
