/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:23:32 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CharacterCenter
public import CatLib.FusionRing.Grading.CenterKernel

/-! # A peripheral value on a simple generator detects all simple values -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option maxHeartbeats 800000
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
set_option backward.isDefEq.respectTransparency false
theorem IsTensorGenerator.character_norm_iff {X : C} [Simple X] (gen : IsTensorGenerator X)
    (χ : GrothendieckRing C →+* ℂ) :
    ‖χ (GrothendieckRing.of X)‖ = fusionFPDim k X ↔
      ∀ i : SimpleClass C, ‖χ (GrothendieckRing.of i.rep)‖ = fusionFPDim k i.rep := by
  refine ⟨?_,fun h => by
    simpa only [GrothendieckRing.of_iso (SimpleClass.repOfIso X),
      fusionFPDim_iso k (SimpleClass.repOfIso X)] using h (SimpleClass.of X)⟩
  intro h
  let B := fusionBasedRingData (C := C) k
  let x := fusionObjectClass k X
  let ψ := χ.comp (grothendieckFusionEquiv k).symm.toRingHom
  have val (Y : C) : ψ (fusionObjectClass k Y) = χ (GrothendieckRing.of Y) := by
    rw [← grothendieckFusionEquiv_of]
    exact congrArg χ ((grothendieckFusionEquiv k).symm_apply_apply _)
  have pos : 0 < fusionFPDim k X := by
    rw [← fusionFPDim_iso k (SimpleClass.repOfIso X)]
    exact fusionFPDim_rep_pos k _
  let z := χ (GrothendieckRing.of X) / (fusionFPDim k X:ℂ)
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_div,h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,div_self pos.ne']
  have eq : ψ x = z * (B.fpDim x:ℂ) := by
    rw [show ψ x = _ from val X,show B.fpDim x = fusionFPDim k X from (fusionFPDim_eq_basedRing k X).symm]
    exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr pos.ne')).symm
  have nv : ψ.toIntLinearMap ≠ 0 :=
    fun e => one_ne_zero ((map_one ψ).symm.trans (LinearMap.congr_fun e 1))
  obtain ⟨_,each⟩ := B.eigenfunctional_on_power (fusionBasedRingData_isFusion k).2
    (fusionObjectClass_nonneg k X) ((isTensorGenerator_iff_powerGenerates k X).mp gen)
    hz ψ.toIntLinearMap nv (fun y => by change ψ (x*y) = _ * ψ y; rw [map_mul,eq])
  intro i
  obtain ⟨n,hn⟩ := (isTensorGenerator_iff_powerGenerates k X).mp gen i
  have v : ψ (fusionClassBasis k i) = z^n * ψ 1 * (B.fpDim (fusionClassBasis k i):ℂ) :=
    each i n hn
  have p := fusionFPDim_rep_pos k i
  rw [← fusionObjectClass_rep,val,map_one,mul_one] at v
  rw [v,norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,
    show B.fpDim (fusionObjectClass k i.rep) = _ from (fusionFPDim_eq_basedRing k i.rep).symm,
    abs_of_pos p]
end CatLib
