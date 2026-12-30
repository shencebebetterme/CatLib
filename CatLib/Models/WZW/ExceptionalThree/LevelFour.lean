/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:39:56 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.LevelOne
public import CatLib.Models.SlTwo.Four
public import CatLib.FusionCategory.Witt.NegativeProduct

/-! # The modularization of the even sector at level four -/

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
open WZW.ExceptionalThree
attribute [local instance] regular
local instance : BraidedFusionCategory ℂ (LocalModules T) := LocalModules.braidedFusion ℂ T Four.etale

theorem gauss [Fintype (SimpleClass (SU2 4))] :
    ribbonGaussSum (RibbonCategory.ribbon (C:=SU2 4)) = 2*(1+2*ω) := by
  have b : twist 4 2 = ω := by
    rw [twist,ω,WZW.ExceptionalThree.q,← Complex.exp_nat_mul]
    congr 1
    norm_num
    ring
  have t : twist 4 3 = -twist 4 1 := by
    rw [← neg_one_mul,← Complex.exp_pi_mul_I,twist,twist,← Complex.exp_add]
    congr 1
    norm_num
    ring
  have d : qdim 4 3 = qdim 4 1 := qdim_reflect 4 1
  rw [standard_gauss]
  change (∑ i : Fin 5, twist 4 i * (qdim 4 i : ℂ)^2) = _
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  norm_num [t,b,twist_zero,qdim_zero,d,middle,show twist 4 4 = 1 from twist_boson 1,
    show qdim 4 4 = 1 from qdim_boson 1]
  ring

theorem charge [Fintype (SimpleClass (SU2 4))] :
    multiplicativeCentralCharge (RibbonCategory.ribbon (C:=SU2 4)) = ξ := by
  rw [multiplicativeCentralCharge,gauss]
  simpa only [Complex.ofReal_ofNat,WZW.ExceptionalThree.ξ] using
    WZW.ExceptionalThree.normalize (1+2*ω) (show (0:ℝ)<2 by norm_num)

theorem modularization : Nonempty (Witt.EquivModels Four.loc sl3) := by
  let _ := SimpleClass.fintype ℂ (SU2 4)
  let _ := SimpleClass.fintype ℂ Four.loc.C
  let _ := SimpleClass.fintype ℂ sl3.C
  exact Witt.equivalence_three (X:=Four.loc) (Y:=sl3) Four.local_dim sl3_dim
    (LocalModules.positiveRibbon T Four.etale (standard_positive 4))
    (WZW.quantumModel_positive _ _)
    ((Witt.charge_local (X:=wittModel 4) T Four.etale (standard_positive 4)).trans
      (Four.charge.trans sl3_charge.symm))

theorem witt : Witt.classOf (wittModel 4) = Witt.classOf sl3 :=
  (Witt.condensation (wittModel 4) T Four.etale).trans
    (Witt.of_equivalence (X:=Four.loc) (Y:=sl3) modularization.some)

end CatLib.SlTwo.SU2.Four
