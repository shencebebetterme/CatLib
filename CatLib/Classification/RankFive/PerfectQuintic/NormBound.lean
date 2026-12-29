/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:26:40 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectQuintic.Indicator
public import CatLib.Classification.RankFive.PerfectQuintic.SecondMoment
public import CatLib.Classification.RankFive.PerfectQuintic.DimensionGap

/-! # Upper bound on the Perron norm in degree five

Combining the neighboring conjugate with the reciprocal moments gives
the bound of Palcoux, *Grothendieck rings of complex fusion categories,
rank 5*, §14.2 (p. 28).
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

theorem small_reciprocal (large : ∀ i : SimpleClass C, i ≠ o → 2 < fusionFPDim ℂ i.rep) :
    Xr 1 < 1 / 25 := by
  have gt := twenty_five rank (dimensions_distinct rank irr deg) large
  change (X : ℂ).re < _
  rw [perronReciprocal_re, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) gt

theorem small_norm (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
    (small : Xr 1 < 1 / 25) (moment : ∑ g : G, Xr g ^ 2 ≤ 3 / 11) :
    ∃ n : ℕ, Odd n ∧ n < 11 ^ 6 ∧ ∏ g : G, σ g D = (n : ℂ) := by
  obtain ⟨n, odd, norm⟩ := odd_norm rank irr deg
  have nz : n ≠ 0 := by intro e; subst n; simp at odd
  have c : Fintype.card G = 5 := (dimensionField_card C).trans deg
  obtain ⟨j, ne, near⟩ := close rank irr deg p hs hp
  have bound := reciprocal_product Xr c (mass rank irr deg) moment 1 small j ne near
  have eq : (∏ g : G, Xr g) = 1 / (n : ℝ) := by
    apply Complex.ofReal_injective
    have each (g : G) : (Xr g : ℂ) = (σ g D)⁻¹ :=
      (perronReciprocal_real C g).trans (perronReciprocal_orbit C g)
    rw [Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one]
    simp only [each, prod_inv_distrib, norm, one_div]
  rw [eq] at bound
  refine ⟨n, odd, ?_, norm⟩
  have lt : (n : ℝ) < 11 ^ 6 :=
    (one_div_lt_one_div (by norm_num) (by positivity)).mp bound
  exact_mod_cast lt

end PerfectQuintic
end CatLib.RankFive
