/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:37:57 +08:00
-/
module

public import CatLib.FusionCategory.EtaleExtensions
public import CatLib.FusionCategory.Witt.Anisotropic

/-! # Proper extensions of a connected étale algebra -/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]

/-- A nontrivial connected étale algebra in the local modules gives a
connected étale extension of the base of at least twice its dimension. -/
theorem exists_nontrivial_extension (T : C) [MonObj T] (ht : IsConnectedEtaleAlgebraObject ℂ T) :
    letI := braidedFusion ℂ T ht
    ¬ IsCompletelyAnisotropic ℂ (LocalModules T) →
      ∃ A : C, ∃ (_ : MonObj A), IsConnectedEtaleAlgebraObject ℂ A ∧
        (∃ u : T ⟶ A, IsMonHom u) ∧ 2 * fusionFPDim ℂ T ≤ fusionFPDim ℂ A := by
  let := ht.1.1
  let := braidedFusion ℂ T ht
  let := (braidedFusion ℂ T ht).rigid
  intro h
  unfold IsCompletelyAnisotropic at h
  push Not at h
  obtain ⟨B,b,hb,proper⟩ := h
  let := hb.1.1
  let M := CommMon.mk B
  let A := (ambientAlgebra T).obj M
  have ha := (ambientAlgebra_connectedEtale_iff ℂ T ht.1.2 M).mpr hb
  let u := (extensionMap T M).hom
  refine ⟨A.X, A.mon, ha, ⟨u.hom, u.isMonHom_hom⟩, ?_⟩
  have d := two_le_fusionFPDim_of_nontrivial_algebra ℂ B hb.not_isZero (not_nonempty_iff.mpr proper)
  change 2 * fusionFPDim ℂ T ≤ fusionFPDim ℂ B.obj.A
  rw [fpDim_carrier ℂ T ht B, mul_comm]
  exact mul_le_mul_of_nonneg_left d (fusionFPDim_pos_of_nonzero ℂ T ht.not_isZero).le

end CatLib.LocalModules
