/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:26:44 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.WeakPointed
public import CatLib.FusionCategory.Fermionic.Fiber
public import CatLib.FusionCategory.Fermionic.SuperCenter
public import CatLib.FusionCategory.Grading.PrimePowerDescent

/-! # A single Ising generator suffices in weak group-theoretical Witt generation -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false

variable {X : Model ℂ}

theorem ising_le (S : AddSubgroup (WittGroup ℂ)) (spin : classOf Ising.model ∈ S) :
    isingSubgroup ℂ ≤ S := by
  rw [isingSubgroup,AddSubgroup.closure_le]
  rintro _ ⟨Y,d,np,rfl⟩
  by_cases an : IsCompletelyAnisotropic ℂ Y.C
  · let := SimpleClass.fintype ℂ Y.C
    have w := weaklyGroupTheoretical_of_nilpotent ℂ Y.C
      (nilpotent_of_primePower_of_charZero ℂ (C:=Y.C) (n:=2) Nat.prime_two (by norm_num; exact d))
    obtain ⟨j,_⟩ := SuperWitt.pointed_complement (X:=Y) an w np
    obtain ⟨i,e⟩ := four_class (X:=Y) d ⟨_,oddLine.map j.F⟩
    rw [e]
    exact S.nsmul_mem spin i.val
  rw [anisotropic_iff_terminal] at an
  push Not at an
  obtain ⟨Z,s⟩ := an
  rw [s.class_eq]
  suffices fusionGlobalFPDim (C:=Z.C) ℂ = 1 by
    rw [zero_of_units Z ((fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits ℂ).mp this)]
    exact S.zero_mem
  cases s with
  | condense A h proper =>
    let := LocalModules.braidedFusion ℂ A h
    let := (LocalModules.braidedFusion ℂ A h).rigid
    have low := one_le_fusionGlobalFPDim ℂ (LocalModules A)
    have drop := LocalModules.four_mul_globalFPDim_le ℂ A h Y.nd proper
    change fusionGlobalFPDim (C:=LocalModules A) ℂ = 1
    linarith

theorem weak_mem (S : AddSubgroup (WittGroup ℂ)) (pt : pointedSubgroup ℂ ≤ S)
    (spin : classOf Ising.model ∈ S) (w : IsWeaklyGroupTheoreticalFusion ℂ X.C) :
    classOf X ∈ S :=
  (sup_le pt (ising_le S spin)) (weak_mem_pointed_ising (Z:=X) w)

end CatLib.Fermionic
