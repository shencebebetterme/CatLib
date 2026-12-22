/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:08:00 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionBlock

/-! # Trace comparison for a scalar multiple of a projector -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit.TransferRestriction
open CategoryTheory MonoidalCategory Limits Finset
open FusionCenter CharacterProjector
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option quotPrecheck false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (p : PivotalStructure C)
variable {X : C}
local notation "t" => pivotalScalarTrace ℂ p X

theorem square_zero (a : X ⟶ X) (sq : a ≫ a = 0) : t a = 0 := by
  let f := factorThruImage a
  let g := image.ι a
  have e : f ≫ g = a := image.fac _
  have z : g ≫ f = 0 := by
    rw [← cancel_epi f,← cancel_mono g,comp_zero,zero_comp,← Category.assoc f g,e,
      Category.assoc,e,sq]
  rw [← e,pivotalScalarTrace_cyclic,z,map_zero]

variable (σ : ℂ ≃ₐ[ℚ] ℂ)
    (pos : ∀ Y : C, ∃ d : ℝ, 0 ≤ d ∧ σ (pivotalDimension ℂ p Y) = d)

include pos

theorem nonneg (a : X ⟶ X) (sq : a ≫ a = a) :
    ∃ d : ℝ, 0 ≤ d ∧ σ (t a) = d := by
  obtain ⟨Y,f,g,fg,gf⟩ := IsIdempotentComplete.idempotents_split _ _ sq
  rw [← gf,pivotalScalarTrace_cyclic,fg]
  change ∃ d : ℝ, 0 ≤ d ∧ σ (quantumDimension ℂ (𝟙 Y ≫ p.iso.hom.app Y)) = d
  rw [Category.id_comp]
  exact pos Y

theorem compare (a b : X ⟶ X) {c : ℂ} (nc : c ≠ 0)
    (sa : a ≫ a = a) (sb : b ≫ b = c • b)
    (ab : a ≫ b = c • a) (ba : b ≫ a = c • a) :
    ∃ d : ℝ, 0 ≤ d ∧ σ (c⁻¹ * t b - t a) = d := by
  have sq : (c⁻¹ • b - a) ≫ (c⁻¹ • b - a) = c⁻¹ • b - a := by
    simp only [Preadditive.sub_comp,Preadditive.comp_sub,Linear.smul_comp,Linear.comp_smul,
      sa,sb,ab,ba,inv_smul_smul₀ nc,smul_sub,sub_self,sub_zero]
  simpa only [map_sub,map_smul,smul_eq_mul] using nonneg p σ pos _ sq

theorem below (a b : X ⟶ X) {c : ℂ} (nc : c ≠ 0)
    (sa : a ≫ a = a) (sb : b ≫ b = c • b)
    (ab : a ≫ b = b) (ba : b ≫ a = b) :
    ∃ d : ℝ, 0 ≤ d ∧ σ (t a - c⁻¹ * t b) = d := by
  have sq : (a - c⁻¹ • b) ≫ (a - c⁻¹ • b) = a - c⁻¹ • b := by
    simp only [Preadditive.sub_comp,Preadditive.comp_sub,Linear.smul_comp,Linear.comp_smul,
      sa,sb,ab,ba,inv_smul_smul₀ nc,sub_self,smul_zero,sub_zero]
  simpa only [map_sub,map_smul,smul_eq_mul] using nonneg p σ pos _ sq

end CatLib.InducedUnit.TransferRestriction
