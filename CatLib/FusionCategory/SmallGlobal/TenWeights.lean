/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:35:40 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.TenRank
public import CatLib.FusionCategory.Codegree.BraidedRows

/-! # Character weight bounds in dimension ten -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Codegree
open scoped Classical ComplexConjugate IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable (P : PivotalStructure C) (hs : P.IsSpherical)
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)
local notation "d" => (fun i : SimpleClass C => pivotalDimension ℂ P (SimpleClass.rep i))

local notation "K" => ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
local notation "D" => fusionGlobalFPDim (C := C) ℂ
open QuadraticCharacter
local notation "R" => Real.sqrt 5
local notation "f" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "v" => (fun i : SimpleClass C => (fusionFPDim ℂ (SimpleClass.rep i) : ℂ))

local notation "χ" => GrothendieckRing C →+* ℂ

def weight (ψ : χ) : ℝ := 10 / (dualCodegree ψ).re

theorem weight_pos (ψ : χ) : 0 < weight ψ := div_pos (by norm_num) (dualCodegree_positive _)

theorem weight_val (ψ : χ) : (weight ψ:ℂ) = 10 / dualCodegree ψ := by
  unfold weight
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,dualCodegree_eq_sum_normSq,Complex.ofReal_re]

theorem weight_conj (τ : ℂ ≃+* ℂ) (ψ : χ) :
    (weight (τ.toRingHom.comp ψ):ℂ) = τ (weight ψ:ℂ) := by
  simp [weight_val,dualCodegree,map_ofNat]

theorem weight_sum (ρ : L → (χ)) (inj : Function.Injective ρ) :
    ∑ i, weight (ρ i) ≤ 10 := by
  have h := character_bound ρ inj (fun i => weight (ρ i)) 10 (by
    intro i
    have nz : dualCodegree (ρ i) ≠ 0 := by
      intro e
      have p := dualCodegree_positive (ρ i)
      simp [e] at p
    rw [weight_val,div_mul_cancel₀ _ nz]
    norm_num)
  simpa using h

variable (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (10:ℂ))
    (eq : ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯ = field P)
    (τ : ℂ ≃+* ℂ) (coord : ∀ x : ℂ, x ∈ ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯ →
      IsIntegral ℤ x → Nonempty (IntegerCoordinates 5 x (τ x)))
include dim hs eq coord

theorem weight_low (ψ : χ) : 2 ≤ weight ψ + weight (τ.toRingHom.comp ψ) := by
  have nz : dualCodegree ψ ≠ 0 := by
    intro e
    have := dualCodegree_positive ψ
    simp [e] at this
  obtain ⟨X,h⟩ := dual_quotient_is_dimension P hs ψ nz
  rw [dim,← weight_val] at h
  have xm : (weight ψ:ℂ) ∈ K := by
    rw [eq,h,pivotalDimension_sum_simples ℂ P X]
    exact (field P).sum_mem fun i _ => (field P).mul_mem (_root_.natCast_mem _ _) (mem P i)
  obtain ⟨⟨a,b,sum,dif,par⟩⟩ := coord _ xm (by rw [h];exact pivotalDimension_isIntegral ℂ P X)
  rw [← weight_conj] at sum dif
  have sm : (a:ℝ) = weight ψ + weight (τ.toRingHom.comp ψ) := by exact_mod_cast sum
  have df : weight ψ - weight (τ.toRingHom.comp ψ) = (b:ℝ)*R := by exact_mod_cast dif
  have x := weight_pos ψ
  have y := weight_pos (τ.toRingHom.comp ψ)
  rw [← sm]
  have p : 0 < a := by exact_mod_cast (show 0 < (a:ℝ) by linarith)
  by_cases z : b = 0
  · rw [z] at par
    exact_mod_cast (show 2 ≤ a by omega)
  have lb : (1:ℝ) ≤ (b:ℝ)^2 := by
    exact_mod_cast (show 1 ≤ b^2 from sq_pos_of_ne_zero z)
  have sq : ((b:ℝ)*R)^2 = (b:ℝ)^2*5 := by rw [mul_pow,Real.sq_sqrt (by norm_num)]
  nlinarith [mul_pos x y]

theorem ten_weight (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) (move : τ F ≠ F) :
    weight f + weight (τ.toRingHom.comp f) ≤ 6 := by
  obtain ⟨ρ,inj,surj⟩ := braided_rows (C := C)
  let ρ' (i : L) := τ.toRingHom.comp (ρ i)
  have inj' : Function.Injective ρ' := by
    intro i j h
    exact inj (RingHom.ext fun x => τ.injective (DFunLike.congr_fun h x))
  let w (i : L) := weight (ρ i) + weight (ρ' i) - 2
  have nn (i : L) : 0 ≤ w i := sub_nonneg.mpr (weight_low P hs dim eq τ coord _)
  have sum : ∑ i, w i ≤ 8 := by
    have rank : (6:ℝ) ≤ Fintype.card (SimpleClass C) := by exact_mod_cast ten_rank P hs dim nw
    simp only [w,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    linarith [weight_sum ρ inj,weight_sum ρ' inj']
  obtain ⟨i,hi⟩ := surj f
  obtain ⟨j,hj⟩ := surj (τ.toRingHom.comp f)
  have df : dualCodegree f = F := fp_degree (RingEquiv.refl ℂ)
  have dg := fp_degree (C := C) τ
  have ne : i ≠ j := by
    rintro rfl
    exact move (dg.symm.trans ((congrArg dualCodegree (hj.symm.trans hi)).trans df))
  have le := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i,j} : Finset L)) (fun k _ _ => nn k)
  rw [Finset.sum_pair ne] at le
  have val : τ (τ F) = F := by
    have memF : F ∈ K := mem_adjoin_simple_self ℚ _
    obtain ⟨⟨t,b,h,_,_⟩⟩ := coord _ memF (of_perron (C := C)).dn.choose
    have hh := congrArg τ h
    rw [map_intCast,map_add] at hh
    linear_combination h-hh
  have fixed : weight (τ.toRingHom.comp (τ.toRingHom.comp f)) = weight f := by
    apply Complex.ofReal_injective
    rw [weight_conj,weight_val,dg,weight_val,df,map_div₀,map_ofNat,val]
  simp only [w,ρ',hi,hj,fixed] at le
  linarith

end CatLib.SmallGlobal
