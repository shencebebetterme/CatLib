/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:38:10 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Phases
public import CatLib.FusionCategory.Fermionic.Extension

/-! # The Ising subgroup vanishes under super base change -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory FusionCenter Witt
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] centerRigid

theorem sVec_extension :
    Extends (SuperWitt.sVec ℂ) (Witt.center ℂ (SVec ℂ)) := by
  let B := SuperWitt.sVec ℂ
  refine ⟨B.positive, (SuperWitt.isMinimalExtension_iff (B := B)
    (U := Witt.center ℂ (SVec ℂ)) _).mpr ?_⟩
  let := FusionCategory.center ℂ (SVec ℂ)
  change 2 * fusionGlobalFPDim (C := SVec ℂ) ℂ = fusionGlobalFPDim (C := Center (SVec ℂ)) ℂ
  rw [globalFPDim_center_of_fusion,SVec.globalFPDim]
  norm_num

theorem baseChange_four {Y : Witt.Model ℂ} (f : Y.HasFermion)
    (d : fusionGlobalFPDim (C := Y.C) ℂ = 4) :
    SuperWitt.baseChange ℂ (classOf Y) = 0 := by
  obtain ⟨U,h,e⟩ := sVec_extension.shift f d
  have a := h.baseChange
  rw [e,map_add,sVec_extension.baseChange] at a
  exact add_left_cancel (a.trans (add_zero _).symm)

theorem baseChange_ising : SuperWitt.baseChange ℂ (classOf Ising.model) = 0 :=
  baseChange_four generator.fermion generator.dim

theorem odd_inverse {b : ℕ} (hb : Odd b) :
    (b^3) • b • classOf Ising.model = classOf Ising.model := by
  have e : b^4 ≡ 1 [MOD 16] := by
    have h : ∀ i : Fin 16, i.val % 2 = 1 → i.val^4 ≡ 1 [MOD 16] := by decide
    have r : b ≡ b%16 [MOD 16] := by simp [Nat.ModEq]
    refine (r.pow 4).trans (h ⟨b%16,Nat.mod_lt _ (by decide)⟩ ?_)
    change b%16%2 = 1
    obtain ⟨k,rfl⟩ := hb
    omega
  rw [← mul_smul,← pow_succ]
  have m := Nat.mod_add_div (b^4) 16
  rw [show b^4%16 = 1 from e] at m
  rw [← m,add_smul,one_smul,mul_comm 16,mul_smul,period,smul_zero,add_zero]

theorem ising_order : addOrderOf (classOf Ising.model) = 16 := by
  apply addOrderOf_eq_prime_pow (p := 2) (n := 3) _ period
  intro e
  have bad : (8 : Fin 16) = 0 := distinct (by
    change 8 • classOf Ising.model = 0 • classOf Ising.model
    rw [zero_smul]
    exact e)
  exact (by decide : (8 : Fin 16) ≠ 0) bad

theorem root_order {x : WittGroup ℂ} {b : ℕ} (h : Odd b)
    (e : 2 • x = b • classOf Ising.model) : addOrderOf x = 32 := by
  apply addOrderOf_eq_prime_pow (p := 2) (n := 4)
  · intro z
    have zz : 8 • classOf Ising.model = 0 := by
      rw [← odd_inverse h,← e,smul_comm 8, ← mul_smul 8 2,show 8*2=2^4 by decide,z,smul_zero]
    have d := addOrderOf_dvd_of_nsmul_eq_zero zz
    rw [ising_order] at d
    exact (by decide : ¬ 16 ∣ 8) d
  · rw [show 2^(4+1) = 16*2 by decide,mul_smul,e,smul_comm,period,smul_zero]

end CatLib.Fermionic
