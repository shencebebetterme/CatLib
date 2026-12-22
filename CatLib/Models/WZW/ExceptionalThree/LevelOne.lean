/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:35:34 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Charge
public import CatLib.Models.WZW.A2LevelOne
public import CatLib.Models.WZW.Fields.TypeE6Low
public import CatLib.Models.WZW.Fields.TypeAAdjoint
public import CatLib.Modular.WZW.TypeE6TwistShift
public import CatLib.Models.WZW.SymplecticFour.Charge

/-! # Opposite pointed level-one modular categories -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000
open scoped Classical
open MonoidalLinear Category
set_option synthInstance.maxSize 4096
attribute [local instance] comm ixFusion localFusion ixRigid localRigid X_simple
open Finset
open scoped ComplexConjugate

abbrev level (t : DynkinType) := Witt.ofCategory ℂ (W t 1) (quantumModel t 1).nondegenerate
abbrev ribbon (t : DynkinType) := RibbonCategory.ribbon (C:=W t 1)

def a : Fin 3 → Weight (.A 2) 1 := ![Weight.vacuum _ _,A2LevelOne.ω₁,A2LevelOne.ω₂]
def e : Fin 3 → Weight .E₆ 1 :=
  ![Weight.vacuum _ _,TypeE6.vector le_rfl true,TypeE6.vector le_rfl false]

theorem a_bij : Function.Bijective a := by
  apply (Fintype.bijective_iff_injective_and_card a).mpr
  exact ⟨show ∀ i j, a i = a j → i = j by decide +kernel,by decide +kernel⟩

theorem e_bij : Function.Bijective e := by
  apply (Fintype.bijective_iff_injective_and_card e).mpr
  exact ⟨show ∀ i j, e i = e j → i = j by decide +kernel,by decide +kernel⟩

theorem a_dim (i) : (a i).qdim = 1 := by
  fin_cases i
  · exact Weight.qdim_vacuum _ _
  · exact TypeA.corner (by decide) le_rfl (a 1) 1 (by decide +kernel)
  · exact TypeA.corner (by decide) le_rfl (a 2) 2 (by decide +kernel)

theorem e_dim (i) : (e i).qdim = 1 := by
  fin_cases i
  · exact Weight.qdim_vacuum _ _
  · exact TypeE6.vector_one
  · exact (TypeE6.vector_same le_rfl false).trans TypeE6.vector_one

theorem a_twist (i) : (a i).twist = ![1,ω,ω] i := by
  have f (j : Fin 2) : (ALevelOne.fundamental 2 j).twist = ω := by
    have c : (ALevelOne.fundamental 2 j).casimir = 8/3 := by
      have h := ALevelOne.casimir_fundamental 2 j
      fin_cases j <;> norm_num at h ⊢ <;> linarith
    rw [Weight.twist,c,DynkinType.dualCoxeter_A,ω,q,←Complex.exp_nat_mul]
    push_cast
    ring_nf
  fin_cases i
  · exact Weight.twist_vacuum _ _
  · exact f 0
  · exact f 1

theorem e_twist (i) : (e i).twist = ![1,ω^2,ω^2] i := by
  have f (s : Bool) : (TypeE6.vector (k:=1) le_rfl s).twist = ω^2 := by
    have c : (TypeE6.vector (k:=1) le_rfl s).casimir = 52/3 := by
      rw [TypeE6.casimir_shift (Weight.vacuum .E₆ 1) _ s (TypeE6.topIndex s)
        (by rw [TypeE6.vector_degree,show (Weight.vacuum .E₆ 1).degree = 0 by decide +kernel,zero_add]),
        Weight.casimir_vacuum]
      have v : TypeE6.signedPosition (Weight.vacuum .E₆ 1).val s (TypeE6.topIndex s) = 24 :=
        by cases s <;> decide +kernel
      rw [v]
      norm_num
    rw [Weight.twist,c,DynkinType.dualCoxeter_E₆,ω,q,←pow_mul,←Complex.exp_nat_mul]
    push_cast
    ring_nf
  fin_cases i
  · exact Weight.twist_vacuum _ _
  · exact f true
  · exact f false

theorem data {t : DynkinType} [Fintype (SimpleClass (W t 1))]
    {w : Fin 3 → Weight t 1} {z : ℂ} (b : Function.Bijective w)
    (d : ∀ i, (w i).qdim = 1) (p : ∀ i, (w i).twist = ![1,z,z] i) :
    fusionGlobalFPDim (C:=W t 1) ℂ = 3 ∧ ribbonGaussSum (ribbon t) = 1+2*z := by
  let l := (Equiv.ofBijective w b).trans (quantumModel t 1).labels
  constructor
  · rw [fusionGlobalFPDim_numbering ℂ l]
    change ∑ i, fusionFPDim ℂ ((quantumModel t 1).labels (w i)).rep ^ 2 = _
    simp [quantumModel_fpDim,d]
  · rw [ribbonGaussSum,←Equiv.sum_comp l]
    simp only [l,Equiv.trans_apply,Equiv.ofBijective_apply,Model.twistScalar_eq,
      quantumModel_qdim,d,p]
    norm_num [Fin.sum_univ_succ,Matrix.cons_val]
    ring

abbrev sl3 := level (.A 2)
abbrev levelE := level .E₆

theorem sl3_dim : fusionGlobalFPDim (C:=sl3.C) ℂ = 3 := by
  let _ := SimpleClass.fintype ℂ sl3.C
  exact (data a_bij a_dim a_twist).1

theorem exceptional_dim_one : fusionGlobalFPDim (C:=levelE.C) ℂ = 3 := by
  let _ := SimpleClass.fintype ℂ levelE.C
  exact (data e_bij e_dim e_twist).1

theorem sl3_charge [Fintype (SimpleClass sl3.C)] :
    multiplicativeCentralCharge (ribbon (.A 2)) = ξ := by
  rw [multiplicativeCentralCharge,(data a_bij a_dim a_twist).2]
  rfl

theorem exceptional_charge [Fintype (SimpleClass levelE.C)] :
    multiplicativeCentralCharge (ribbon .E₆) = conj ξ := by
  rw [multiplicativeCentralCharge,(data e_bij e_dim e_twist).2,
    ξ,map_div₀,Complex.conj_ofReal,← Complex.norm_conj (1+2*ω)]
  simp [third_conj,map_ofNat]

theorem local_equiv : Nonempty (LinearBraidedEquivalence ℂ Local levelE.C) := by
  let _ := SimpleClass.fintype ℂ Local
  let _ := SimpleClass.fintype ℂ levelE.C
  exact Witt.equivalence_three (X:=loc) (Y:=levelE) local_dim exceptional_dim_one
    loc_positive (quantumModel_positive _ _) (loc_charge.trans exceptional_charge.symm)

end CatLib.WZW.ExceptionalThree
