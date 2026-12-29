/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:25:26 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectQuintic.FullOrbit
public import CatLib.Classification.RankFive.Indicators
public import CatLib.Classification.RankFive.QuinticNorm
public import CatLib.FusionCategory.Indicators.ReciprocalOrbit

/-! # An indicator neighbor of the Perron reciprocal

For Palcoux, *Grothendieck rings of complex fusion categories, rank 5*,
§14.2, p. 28, the odd norm gives a conjugate equal to the indicator
average. Independence of the simple columns forces that conjugate to
be different from the Perron reciprocal.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector
  Codegree InducedUnit Frobenius.Tower.OrbitDegree Finset
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "A" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)

namespace PerfectQuintic
open FusionCenter
variable (rank : Fintype.card (SimpleClass C) = 5)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (deg : Module.finrank ℚ (dimensionField C) = 5)

attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "σ" => dimensionFieldLift C
local notation "X" => perronReciprocal C
set_option quotPrecheck false
local notation "Xr" => (fun g : dimensionField C ≃ₐ[ℚ] dimensionField C =>
  (g (perronReciprocal C) : ℂ).re)

include rank irr deg

theorem mass : ∑ g : G, Xr g = 1 := by
  have inj := perron_lift_injective rank irr σ (dimensionFieldLift_apply C)
  have card : Fintype.card G = Fintype.card I := by rw [dimensionField_card C, deg, rank]
  have t := full_unit_column _ inj card o
  have c (g : G) : dualCodegree ((σ g).toRingHom.comp d) = σ g D := by
    rw [dualCodegree_comp, fp_codegree]
    rfl
  simp only [row_unit, c, one_div, ← perronReciprocal_orbit, ite_true] at t
  exact Complex.ofReal_injective (by
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    simp only [perronReciprocal_real]
    exact t)

theorem odd_norm : ∃ n : ℕ, Odd n ∧ ∏ g : G, σ g D = (n : ℂ) := by
  obtain ⟨n, odd, eq⟩ := quintic_perron_odd rank irr deg
  refine ⟨n, odd, Eq.trans ?_ eq⟩
  exact prod_congr rfl fun g _ => dimensionFieldLift_apply C g ⟨_, globalFPDim_mem_dimensionField⟩

variable (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))

include hs hp

private theorem indicator_conjugate : ∃ g : G, (indicatorPerron p hs hp : ℂ) = (g X : ℂ) := by
  obtain ⟨n, odd, eq⟩ := odd_norm rank irr deg
  let z := ∏ g ∈ univ.erase (1 : G), σ g D
  have iz : IsIntegral ℤ z := IsIntegral.prod _ (fun g _ =>
    (fusionGlobalFPDim_isIntegral (C := C) ℂ).map
      (((σ g).toRingHom.comp Complex.ofRealHom).toIntAlgHom))
  have f : dualCodegree d * z = (n : ℂ) := by
    rw [fp_codegree, ← eq, ← mul_prod_erase _ _ (mem_univ 1),
      dimensionFieldLift_one C globalFPDim_mem_dimensionField]
  obtain ⟨τ, t⟩ := odd_codegree_indicator_of_mul rank p hs d iz f odd
  rw [fp_codegree] at t
  simp only [RingHom.comp_apply, fusionFPCharacter_of] at t
  let g := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ℂ) K τ
  refine ⟨g, ?_⟩
  have ag : (g X : ℂ) = τ (X : ℂ) := AlgEquiv.restrictNormal_commutes τ K X
  rw [ag, perronReciprocal_val, map_inv₀, indicatorPerron_val]
  exact t

theorem close : ∃ g : G, g ≠ 1 ∧ Xr g ≤ Xr 1 + 2 * Real.sqrt (Xr 1) := by
  obtain ⟨g, eq⟩ := indicator_conjugate rank irr deg p hs hp
  refine ⟨g, ?_, ?_⟩
  · rintro rfl
    apply indicator_not_unit rank irr deg p
    change (indicatorPerron p hs hp : ℂ) = (X : ℂ) at eq
    rw [indicatorPerron_val, perronReciprocal_val, ← one_div] at eq
    exact (div_left_inj' (by exact_mod_cast (fusionGlobalFPDim_pos (C := C)).ne')).mp eq
  · exact (Complex.re_le_norm _).trans
      (by rw [← eq]; exact indicatorPerron_sharp_norm_le p hs hp rank)

end PerfectQuintic
end CatLib.RankFive
