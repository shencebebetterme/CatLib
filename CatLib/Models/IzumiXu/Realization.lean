/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:01:24 +08:00
-/
module

public import CatLib.Models.IzumiXu.Diagonal
public import CatLib.FusionCategory.Dimension.BimoduleCarrier
public import CatLib.FusionCategory.Dimension.SmallModels

/-! # Realizing (√7 + √3)/2

The fixed line has dimension √3 (3 + √21)/2. Passing to bimodules
for the diagonal algebra divides this by three.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Diagonal
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open scoped Classical
open FusionMultiplicity
set_option maxRecDepth 4096

abbrev A := groupData.algebra

theorem alg_dim : fusionFPDim ℂ A.X = 3 := by
  let := SimpleClass.fintype ℂ Space
  let e : I ≃ SimpleClass Space := GradedVec.simpleClassEquiv ℂ
  rw [fusionFPDim_sum_simples,← Equiv.sum_comp e]
  trans ∑ i : I, if i ∈ S then (1:ℝ) else 0
  · apply Finset.sum_congr rfl
    intro i _
    let := GradedVec.simple_line ℂ i
    let u : (e i).rep ≅ line i := SimpleClass.repOfIso (line i)
    have m : Module.finrank ℂ ((e i).rep ⟶ A.X) = if i ∈ S then 1 else 0 :=
      ((Linear.homCongr ℂ u (Iso.refl A.X)).trans (homFromLine i A.X)).finrank_eq.trans
        (GradedVec.supportedLines_finrank ℂ S (Set.toFinite _) i)
    rw [m,fusionFPDim_iso ℂ u,line_dim]
    split
    · rename_i h
      obtain ⟨a,rfl⟩ := h
      have hn : ∀ a, g a ≠ 3 := by decide +kernel
      simp [dim,diag,dimension,hn]
    · simp
  · rw [← Finset.sum_filter]
    have h : Finset.univ.filter (· ∈ S) = Finset.univ.image diag := by
      ext i
      simp [S]
    have inj : Function.Injective diag := fun _ _ he =>
      TambaraYamagami.Label.grp.inj (congrArg Prod.snd he)
    rw [h,Finset.sum_const,Finset.card_image_of_injective _ inj,Finset.card_univ]
    norm_num [Group,ZMod.card]

theorem fixed_dim : fusionFPDim ℂ fixed.X = ((Real.sqrt 7+Real.sqrt 3)/2)*3 := by
  change fusionFPDim ℂ (line Y) = _
  rw [line_dim]
  norm_num [dim,Y,dimension,t,Branch.mult,Group,ZMod.card]
  rw [show (21:ℝ) = 7*3 by norm_num,Real.sqrt_mul (by norm_num)]
  nlinarith [congrArg (Real.sqrt 7 * ·) (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))]

theorem realized : FusionCategory.Realizes ((Real.sqrt 7+Real.sqrt 3)/2) := by
  let : Simple (RightModules.regular A.X) := groupData.simple_regular
  let : Simple fixed.X := GradedVec.simple_line ℂ Y
  let sep := groupData.separable
  let : Nonempty (SimpleClass (RightModules A.X)) :=
    ⟨SimpleClass.of (RightModules.regular A.X)⟩
  have irr := RightModules.indecomposable_of_simple_regular A.X
    (RightModules.semisimple_of_fusion ℂ sep) (inferInstance)
  let := bimoduleFusion ℂ A sep irr
  let := (bimoduleFusion ℂ A sep irr).rigid
  let : Simple fixed := DualModuleCategory.simple_of_carrier ℂ A sep fixed
  refine ⟨Bimod A A,inferInstance,bimoduleFusion ℂ A sep irr,SimpleClass.of fixed,?_⟩
  refine (fusionFPDim_iso ℂ (SimpleClass.repOfIso fixed)).trans ?_
  have h : fusionFPDim ℂ fixed.X = fusionFPDim ℂ fixed * fusionFPDim ℂ A.X :=
    DualModuleCategory.fpDim_carrier ℂ A sep fixed
  rw [fixed_dim,alg_dim] at h
  exact mul_right_cancel₀ (by norm_num : (3:ℝ) ≠ 0) h.symm

end CatLib.IzumiXu.Diagonal
