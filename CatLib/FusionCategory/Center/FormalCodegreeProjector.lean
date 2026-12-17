/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionCategory.Center.CharacterTransfer
public import CatLib.FusionCategory.Center.PositiveCharacter

/-! # The Frobenius–Perron projector on induction of the unit

The sum of transfer operators weighted by a positive dimension character is
a common eigenvector under fusion. Dividing this endomorphism by the global
Frobenius–Perron dimension makes it an idempotent in the actual center.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
namespace CatLib
open FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  (p : PivotalStructure C) (χ : GrothendieckRing C →+* ℝ)

/-- The fusion-algebra element of the positive character, acting on the induced unit. -/
def fpTransferSum : centralInductionObj ℂ (𝟙_ C) ⟶ centralInductionObj ℂ (𝟙_ C) :=
  ∑ i : SimpleClass C, (χ (GrothendieckRing.of i.rep) : ℂ) • transferEnd ℂ p i.rep

/-- The positive dimension character is an eigencharacter for simple transfers. -/
theorem fpTransferSum_comp (hpos : ∀ i : SimpleClass C, 0 < χ (GrothendieckRing.of i.rep)) (i : SimpleClass C) :
    fpTransferSum p χ ≫ transferEnd ℂ p i.rep = (χ (GrothendieckRing.of i.rep) : ℂ) • fpTransferSum p χ := by
  let ψ := Complex.ofRealHom.comp χ
  exact CharacterProjector.transferSum_comp p ψ
    (fun j => congrArg (fun x : ℝ => (x : ℂ)) (ModularDimension.character_rightDual χ hpos j.rep)) i

/-- The unnormalized positive-character sum scales its own square by FPdim. -/
theorem fpTransferSum_square (hpos : ∀ i : SimpleClass C, 0 < χ (GrothendieckRing.of i.rep)) :
    fpTransferSum p χ ≫ fpTransferSum p χ = (fusionGlobalFPDim (C := C) ℂ : ℂ) • fpTransferSum p χ := by
  conv_lhs => arg 2; unfold fpTransferSum
  rw [Preadditive.comp_sum, ModularDimension.globalFPDim_of_character χ hpos, Complex.ofReal_sum]
  simp_rw [Linear.comp_smul, fpTransferSum_comp p χ hpos, smul_smul, Complex.ofReal_pow, pow_two, Finset.sum_smul]

/-- The central idempotent projecting to the positive dimension character. -/
def fpTransferProjector : centralInductionObj ℂ (𝟙_ C) ⟶ centralInductionObj ℂ (𝟙_ C) :=
  (fusionGlobalFPDim (C := C) ℂ : ℂ)⁻¹ • fpTransferSum p χ

theorem fpTransferProjector_idempotent (hpos : ∀ i : SimpleClass C, 0 < χ (GrothendieckRing.of i.rep)) :
    fpTransferProjector p χ ≫ fpTransferProjector p χ = fpTransferProjector p χ := by
  have pos : 0 < fusionGlobalFPDim (C := C) ℂ := by
    rw [ModularDimension.globalFPDim_of_character χ hpos]
    exact Finset.sum_pos (fun i _ => sq_pos_of_pos (hpos i)) (Finset.univ_nonempty_iff.mpr ⟨fusionUnitClass ℂ⟩)
  have hn : (fusionGlobalFPDim (C := C) ℂ : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  unfold fpTransferProjector
  rw [Linear.smul_comp, Linear.comp_smul, fpTransferSum_square p χ hpos, smul_smul, smul_smul]
  congr 1
  field_simp

end CatLib
