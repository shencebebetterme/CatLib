/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:24:20 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.LevelTwo
public import CatLib.Models.SlTwo.LowLevels

/-! # The SU(2) level-two Witt generator -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory FusionCenter Transitive Fermionic Complex
open scoped Classical ComplexConjugate
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (k : ℕ)
local notation "R" => RibbonCategory.ribbon (C:=SU2 k)

theorem standard_positive : PositiveRibbon (R) := by
  apply (positiveRibbon_iff _).mpr
  intro j
  obtain ⟨i,rfl⟩ := (labels k).surjective j
  exact ⟨_,qdim_pos k i,weight_dim k i⟩

abbrev wittModel : Witt.Model ℂ :=
  Witt.ofCategory ℂ (SU2 k)
    ((R).isModular_iff_isMugerNondegenerate.mp (data k).modular)

theorem even_extension (s : SuperCenter ℂ (EvenPart k)) (pos : 0 < k) :
    letI := BraidedFusionCategory.ofExisting ℂ (EvenPart k)
    Extends {C:=EvenPart k,base:=s} (wittModel k) := by
  let := BraidedFusionCategory.ofExisting ℂ (EvenPart k)
  let j : LinearBraidedEmbedding ℂ (EvenPart k) (SU2 k) :=
    { F := (adjoint k).property.ι, ff := (adjoint k).property.fullyFaithfulι }
  exact ⟨j,(SuperWitt.isMinimalExtension_iff _).mpr (even_half pos)⟩

theorem standard_gauss [Fintype (SimpleClass (SU2 k))] : ribbonGaussSum (R) =
    ∑ i : Weight k, twist k i * (qdim k i : ℂ)^2 := by
  rw [ribbonGaussSum,← Equiv.sum_comp (labels k)]
  simp only [weight_dim,weight_twist]

theorem charge_two [Fintype (SimpleClass (SU2 2))] :
    multiplicativeCentralCharge (RibbonCategory.ribbon (C:=SU2 2)) = Ising.ζ^3 := by
  have t : twist 2 2 = -1 := by
    refine Eq.trans ?_ exp_pi_mul_I
    rw [twist]
    congr 1
    norm_num
  have d : qdim 2 2 = 1 := by
    rw [qdim_eq_div_sin]
    norm_num
    rw [show Real.pi * 3 / 4 = Real.pi - Real.pi/4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four,div_self (by positivity)]
  have eq : ribbonGaussSum (RibbonCategory.ribbon (C:=SU2 2)) =
      twist 2 1 * (qdim 2 1 : ℂ)^2 := by
    rw [standard_gauss]
    change (∑ i : Fin 3, twist 2 i * (qdim 2 i : ℂ)^2) = _
    rw [Fin.sum_univ_three,d,t,qdim_zero,twist_zero]
    ring_nf
  have p := qdim_pos 2 1
  rw [multiplicativeCentralCharge,eq,norm_mul,norm_twist,norm_pow,norm_real,Real.norm_of_nonneg p.le,
    one_mul,ofReal_pow,mul_div_cancel_right₀ _ (by exact_mod_cast (pow_ne_zero 2 p.ne')),
    twist_level_two_spin,Ising.twist_spin]

theorem ising_generator :
    Witt.classOf (wittModel 2) = 3 • Witt.classOf Ising.model := by
  let := SimpleClass.fintype ℂ (SU2 2)
  let := BraidedFusionCategory.ofExisting ℂ (EvenPart 2)
  obtain ⟨s⟩ := slight_even (k:=2) (m:=0) rfl
  let B : SuperWitt.Model ℂ := {C:=EvenPart 2,base:=s}
  obtain ⟨j,_⟩ := (show Extends B (wittModel 2) from even_extension 2 s (by decide))
  have f : (wittModel 2).HasFermion := ⟨_,(oddLine.map B.base.F).map j.F⟩
  have d : fusionGlobalFPDim (C:=SU2 2) ℂ = 4 := by
    rw [← even_half (k:=2) (by decide),level_two]
    norm_num
  obtain ⟨Y,y,e⟩ := representatives 3
  exact ((Witt.FermionicFour.of_ribbon f d (standard_positive 2) charge_two).class_eq y).trans e

end CatLib.SlTwo.SU2
