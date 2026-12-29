/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:00:45 +08:00
-/
module

public import CatLib.FusionCategory.Center.OddTwistSupport
public import CatLib.FusionCategory.Center.CoprimeMoments
public import CatLib.FusionCategory.Dimension.ExponentPrimes
public import CatLib.FusionCategory.Center.CharacterLabel

/-! # Second indicators at characters of odd formal codegree

This is the prime-to-two specialization of (4.3) of S. Palcoux,
*Grothendieck rings of complex fusion categories: rank 5*. We obtain a
single automorphism for all such characters. For rational codegrees
the character has value one on the second-indicator class.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory InducedUnit CharacterProjector
open scoped Classical
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "V" => ribbonCenterOfSpherical ℂ p hs
local notation "L" => SimpleClass (Center C)
local notation "u" => fusionUnitClass (C := Center C) ℂ

section
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

variable (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)

include hs ht in
theorem odd_character_moments (e : SimpleClass C ≃ R) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ (χ : R) {z : ℂ} {f : ℕ}, IsIntegral ℤ z →
      dualCodegree χ * z = f → Odd f → ∀ A : L, twistScalar ℂ r A = 1 →
      (∀ W : L, centerNormalizedS p r A W =
        χ (GrothendieckRing.of W.rep.1) / dualCodegree χ) →
      ∀ j : L, twistScalar ℂ r j = 1 →
      ∑ i : L, centerNormalizedS p r j i * twistScalar ℂ r i ^ 2 * centerNormalizedS p r i A =
        σ (centerNormalizedS p r A j) := by
  obtain ⟨σ,h⟩ := odd_support_moments p hs r ht
  exact ⟨σ,fun χ _ _ iz hf odd A ha row => h A ha
    (odd_twist_support p hs r ht e χ iz hf odd A row)⟩

end

include hs
theorem odd_character_indicators (e : SimpleClass C ≃ R) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ (χ : R) {z : ℂ} {f : ℕ}, IsIntegral ℤ z →
      dualCodegree χ * z = f → Odd f →
      (∑ i : SimpleClass C, secondIndicator p i.rep * χ (GrothendieckRing.of i.rep)) /
        dualCodegree χ = (σ (dualCodegree χ))⁻¹ := by
  let := FusionCategory.center ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨σ,h⟩ := odd_character_moments p hs (V) (centerBraidingTwist_induced p) e
  refine ⟨σ,?_⟩
  intro χ z f iz hf odd
  obtain ⟨ha,-,row⟩ := characterLabel_spec p hs χ
  let i : (u).rep.1 ≅ 𝟙_ C := (Center.forget C).mapIso (fusionUnitClassRepIso ℂ)
  rw [← Restriction.indicator_column p hs (V) (centerBraidingTwist_induced p) χ _ row,
    h χ iz hf odd _ ha row (u) (twistScalar_vacuum _),row,GrothendieckRing.of_iso i,
    GrothendieckRing.of_unit,map_one,one_div,map_inv₀]

theorem odd_character_indicator (e : SimpleClass C ≃ R)
    (χ : R) {f : ℕ} (hf : dualCodegree χ = f) (odd : Odd f) :
    ∑ i : SimpleClass C, secondIndicator p i.rep * χ (GrothendieckRing.of i.rep) = 1 := by
  obtain ⟨σ,h⟩ := odd_character_indicators p hs e
  have val := h χ isIntegral_one ((mul_one _).trans hf) odd
  have nz : dualCodegree χ ≠ 0 :=
    fun z => (dualCodegree_positive χ).ne' (congrArg Complex.re z)
  rw [hf,map_natCast,← one_div,← hf] at val
  exact (div_left_inj' nz).mp val

end CatLib.FusionCenter
