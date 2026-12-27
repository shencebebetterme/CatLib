/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:38:56 +08:00
-/
module

public import CatLib.Models.SlTwo.SixPhase
public import CatLib.Models.SlTwo.BosonAlgebra
public import CatLib.FusionCategory.Dimension.LocalGlobal

/-! # The regular order-two algebra at level four -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.Four
open CategoryTheory MonoidalCategory FusionCenter Transitive Fermionic Limits
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev J := labels 4 4
abbrev T := 𝟙_ (SU2 4) ⊞ J.rep

theorem dim : fusionFPDim ℂ J.rep = 1 := Boson.dim 1
theorem square : Nonempty (J.rep ⊗ J.rep ≅ 𝟙_ (SU2 4)) := Boson.square 1
theorem self : (β_ J.rep J.rep).hom = 𝟙 _ := Boson.self 1

@[instance_reducible] def regular : MonObj T := Boson.regular 1
attribute [local instance] regular

theorem etale : IsConnectedEtaleAlgebraObject ℂ T := Boson.etale 1 (by decide)

theorem total : fusionGlobalFPDim (C:=SU2 4) ℂ = 12 := by
  rw [globalFPDim]
  norm_num [Real.sin_pi_div_six]

theorem fundamental : qdim 4 1 = Real.sqrt 3 := by
  rw [qdim_eq_div_sin]
  norm_num [Real.sin_pi_div_six]
  rw [show Real.pi * 2 / 6 = Real.pi/3 by ring,Real.sin_pi_div_three]
  ring

theorem middle : qdim 4 2 = 2 := by
  rw [qdim_eq_div_sin]
  norm_num [Real.sin_pi_div_six]
  rw [show Real.pi * 3 / 6 = Real.pi/2 by ring,Real.sin_pi_div_two]
  ring

abbrev loc := (wittModel 4).condense T etale

local instance : Fintype (SimpleClass (SU2 4)) := SimpleClass.fintype ℂ _
local instance : BraidedFusionCategory ℂ (LocalModules T) := LocalModules.braidedFusion ℂ T etale

theorem local_dim : fusionGlobalFPDim (C:=loc.C) ℂ = 3 := by
  have d : fusionFPDim ℂ T = 2 := by
    have h : fusionFPDim ℂ T = fusionFPDim ℂ (𝟙_ (SU2 4)) + fusionFPDim ℂ J.rep :=
      fusionFPDim_bicone ℂ (BinaryBiproduct.bicone (𝟙_ (SU2 4)) J.rep) biprod.total
    rw [h,fusionFPDim_unit,dim]
    norm_num
  have eq := LocalModules.globalFPDim ℂ T etale (wittModel 4).nd
  rw [total,d] at eq
  exact eq.trans (by norm_num)

end CatLib.SlTwo.SU2.Four
