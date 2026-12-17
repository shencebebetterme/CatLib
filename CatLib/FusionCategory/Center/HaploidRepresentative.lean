/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:54:52 +08:00
-/
module

public import CatLib.FusionCategory.Center.FullCenterCriterion
public import CatLib.FusionCategory.IndecomposablePresentation

/-! # Haploid Morita representatives -/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (A : Mon C)

/-- A connected separable algebra is simple even as a right module. -/
theorem simple_of_haploid (sep : IsSeparableAlgebraObject A.X)
    (h : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1) :
    Simple ((toActionModules A A).obj (Bimod.regular A)) := by
  let U := (leftActionMonad (RightModules A.X) A.X).forget
  let R := (toActionModules A A).obj (Bimod.regular A)
  let : Simple (U.obj R) :=
    RightModules.simple_regular_of_finrank_one ℂ A.X (RightModules.semisimple_of_fusion ℂ sep _) h
  exact U.simple_of_simple_obj R

/-- The haploid part of Kong–Runkel, Proposition 4.10(ii), with separability
and simplicity of the representative. -/
theorem haploid_representative [Simple ((toActionModules A A).obj (Bimod.regular A))] :
    ∃ B : Mon C, IsSeparableAlgebraObject B.X ∧ Module.finrank ℂ (𝟙_ C ⟶ B.X) = 1 ∧
      Simple ((toActionModules B B).obj (Bimod.regular B)) ∧ AlgebraMoritaEquivalent A B := by
  let := RightModules.linearModuleCategory ℂ A.X
  obtain ⟨B,sep,h,E,_⟩ :=
    (ModuleInternalHom.indecomposable_iff_connected_presentation ℂ C (RightModules A.X)).mp
      (simple_modules A)
  exact ⟨B,sep,h,simple_of_haploid B sep h,(algebraMoritaEquivalent_iff A B).mpr ⟨E⟩⟩

end CatLib.Bimodule
