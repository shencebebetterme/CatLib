/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:02:04 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Bounds
public import CatLib.Classification.RankFive.DimensionField
public import CatLib.FusionCategory.Sphericalization.AbelianDimensionField

/-!
# The quadratic dimension field in the mixed involution case

The involution orbit selects a nonidentity automorphism of the dimension
field. Its action on the two normalized traces agrees with the gaps in
the three-row calculation.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.InvolutionOrbit.Orbit
open CategoryTheory IntrinsicSphericalization FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {o : InvolutionOrbit C} (q : Orbit o)
local notation "K" => dimensionField C
local notation "D" => fusionGlobalFPDim (C := C) ℂ

include q in
theorem degree (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) : Module.finrank ℚ K = 2 :=
  (perron_orbit_card o.rank irr).symm.trans q.orbit_card

local instance : IsAbelianGalois ℚ (dimensionField C) := dimensionField_isAbelianGalois C

/-- The conjugation exchanging the two Perron rows. -/
def conjugation : K ≃ₐ[ℚ] K := q.σ.restrictNormal (dimensionField C)

theorem conjugation_ne : q.conjugation ≠ 1 := by
  intro h
  apply q.move
  let A : dimensionField C := ⟨(D : ℂ),globalFPDim_mem_dimensionField⟩
  have e := AlgEquiv.restrictNormal_apply (dimensionField C) q.σ A
  change (q.conjugation A : ℂ) = _ at e
  rw [h] at e
  exact e.symm

theorem delta_field :
    (q.conjugation (perronReciprocal C) : ℂ).re - (perronReciprocal C : ℂ).re = q.delta := by
  rw [conjugation,AlgEquiv.restrictNormal_apply,perronReciprocal_re]
  change (q.σ ((D : ℂ)⁻¹)).re - D⁻¹ = _
  rw [map_inv₀,← q.cast_otherD,← Complex.ofReal_inv,Complex.ofReal_re,delta,one_div,one_div]

theorem gamma_field (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ)) :
    (q.conjugation (indicatorPerron p hs hp) : ℂ).re - (indicatorPerron p hs hp : ℂ).re =
      q.gamma (o.movingSign p) (o.fixedSign p) := by
  rw [conjugation,AlgEquiv.restrictNormal_apply,other_indicator_weight p hs hp q,
    o.indicator_weight p hs hp,Complex.ofReal_re,Complex.ofReal_re]
  rfl

end CatLib.RankFive.InvolutionOrbit.Orbit
