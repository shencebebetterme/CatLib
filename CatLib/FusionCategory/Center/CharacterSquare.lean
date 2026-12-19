/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:29:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.RestrictionExtension
public import CatLib.FusionCategory.Grading.ModularCharacterCenter

/-! # Formal codegrees of characters pulled up to the center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Restriction
open CategoryTheory MonoidalCategory GrothendieckRing ModularDimension
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid fusionCategory_center
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "K" => GrothendieckRing C
local notation "V" => averageUnit (C := C)
local notation "D" => fusionGlobalFPDim (C := C) ℂ
set_option backward.isDefEq.respectTransparency false

variable (χ : GrothendieckRing C →+* ℂ)

theorem character_average :
    χ (V) = ∑ i : I, χ (of i.rep) * conj (χ (of i.rep)) := by
  simp only [averageUnit_eq_sum,map_sum,map_mul,character_dual_eq_conjugate]

theorem character_average_real :
    χ (V) = ((∑ i : I, ‖χ (of i.rep)‖ ^ 2 : ℝ) : ℂ) := by
  rw [character_average,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,mul_comm]

theorem fp_average : fusionFPCharacter ℂ (V) = D := by
  have pos (i : I) : 0 < fusionFPCharacter ℂ (of i.rep) := by
    rw [fusionFPCharacter_of]; exact fusionFPDim_rep_pos ℂ _
  rw [globalFPDim_of_character (fusionFPCharacter ℂ) pos,averageUnit_eq_sum,map_sum]
  simp only [map_mul,character_rightDual _ pos,sq]

attribute [local instance] FusionCategory.center
variable [Fintype (SimpleClass (Center C))]

theorem character_induced (i : I) :
    ∑ b : L, (coeff b i : ℂ) * χ (of b.rep.1) = χ (V) * χ (of i.rep) := by
  let ψ := χ.comp forgetRingHom
  have h : ψ (of (centralInductionObj ℂ i.rep)) = χ (V) * χ (of i.rep) := by
    simp only [ψ,RingHom.comp_apply,forgetRingHom_of]
    change χ (of (inductionEnd i.rep)) = _
    rw [character_induction,averageUnit_eq_sum,map_sum]
    simp only [map_mul]
  rw [of_eq_sum_simples ℂ] at h
  simpa only [ψ,map_sum,map_mul,map_natCast,zsmul_eq_mul,Int.cast_natCast,induction_coeff,
    RingHom.comp_apply,forgetRingHom_of] using h

/-- No self-duality or commutativity assumption is needed for this square formula. -/
theorem character_square :
    (χ.comp forgetRingHom) (averageUnit (C := Center C)) = χ (V) ^ 2 := by
  rw [character_average]
  simp only [RingHom.comp_apply,forgetRingHom_of]
  have restr (b : L) :
      conj (χ (of b.rep.1)) = ∑ i : I, (coeff b i : ℂ) * conj (χ (of i.rep)) := by
    rw [of_eq_sum_simples ℂ]
    simp [coeff,zsmul_eq_mul]
  simp_rw [restr,Finset.mul_sum]
  rw [Finset.sum_comm,sq]
  calc
    _ = ∑ i : I, (∑ b : L, (coeff b i : ℂ) * χ (of b.rep.1)) * conj (χ (of i.rep)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp_rw [character_induced,mul_assoc,← Finset.mul_sum,← character_average]

end CatLib.FusionCenter.Restriction
