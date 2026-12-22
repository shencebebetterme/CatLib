/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:37:53 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.TenWeights

/-! # Candidate Perron dimensions in premodular dimension ten -/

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

theorem golden_weight {x y : ℝ} (px : 0 < x) (py : 0 < y) (lt : x < 1)
    (bound : x+y ≤ 6) (c : IntegerCoordinates 5 (x:ℂ) (y:ℂ)) :
    ∃ k : ℤ, (k=1 ∨ k=2) ∧ (k:ℝ)*x = 3-R ∧ (k:ℝ)*y = 3+R := by
  obtain ⟨a,b,s,dif,par⟩ := c
  have tr : (a:ℝ) = x+y := by exact_mod_cast s
  have sub : x-y = (b:ℝ)*R := by exact_mod_cast dif
  have lo : 2 < R := by nlinarith [Real.sqrt_nonneg 5,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hi : R < 5/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have pa : 1 ≤ a := by exact_mod_cast (show 0 < (a:ℝ) by linarith)
  have ua : a ≤ 6 := by exact_mod_cast (show (a:ℝ) ≤ 6 by linarith)
  have lb : -2 ≤ b := by
    by_contra! h
    have v' : (b:ℝ) ≤ -3 := by exact_mod_cast (show b ≤ -3 by omega)
    nlinarith
  have ub : b ≤ 0 := by
    by_contra! h
    have v' : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    nlinarith
  norm_num at par
  interval_cases b
  · norm_num at sub
    have : 4 < a := by exact_mod_cast (show 4 < (a:ℝ) by linarith)
    have e : a = 6 := by omega
    rw [e,Int.cast_ofNat] at tr
    exact ⟨1,.inl rfl,by push_cast;linarith,by push_cast;linarith⟩
  · norm_num at sub
    have : 2 < a ∧ a < 5 := by exact_mod_cast (show 2 < (a:ℝ) ∧ (a:ℝ) < 5 by constructor <;> linarith)
    have e : a = 3 := by omega
    rw [e,Int.cast_ofNat] at tr
    exact ⟨2,.inr rfl,by push_cast;linarith,by push_cast;linarith⟩
  · norm_num at sub
    have : a < 2 := by exact_mod_cast (show (a:ℝ) < 2 by linarith)
    omega

include hs in
theorem ten_mass (dim : (∑ i, d i ^ 2) = (10:ℂ)) (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃ (τ : ℂ ≃+* ℂ) (k : ℤ), τ F ≠ F ∧ (k=1 ∨ k=2) ∧
      D = (5*k:ℝ)*(3+R)/2 ∧ (15*k:ℂ) = F + τ F ∧
      ∀ x : ℂ, x ∈ K → IsIntegral ℤ x → Nonempty (IntegerCoordinates 5 x (τ x)) := by
  obtain ⟨eq,τ,move,coord⟩ := ten_radical P hs dim nw
  have gt : 10 < D := by
    have u := norm_sum_le Finset.univ (fun i : L => d i ^ 2)
    rw [dim,show ‖(10:ℂ)‖ = 10 by norm_num] at u
    refine lt_of_le_of_ne ?_ (fun h => nw ⟨10,by norm_num;exact h.symm⟩)
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl L)]
    refine u.trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_galois_pivotalDimension_le P AlgEquiv.refl i) _
  have df : dualCodegree f = F := fp_degree (RingEquiv.refl ℂ)
  let x := weight f
  let y := weight (τ.toRingHom.comp f)
  have vx : (x:ℂ) = 10/F := by rw [weight_val,df]
  have vy : (y:ℂ) = 10/τ F := by rw [weight_conj,vx,map_div₀,map_ofNat]
  have xi := dimension_div_perron (fun i : L => P.iso.app i.rep)
  rw [intrinsic_eq_spherical _ P hs,dim,← vx] at xi
  have xm : (x:ℂ) ∈ K := by rw [vx]; exact div_mem (by norm_num) (mem_adjoin_simple_self ℚ _)
  have c := coord _ xm xi
  rw [← weight_conj] at c
  have xD : x*D = 10 := by
    exact_mod_cast (show (x:ℂ)*F = 10 by rw [vx,div_mul_cancel₀ _ of_perron.ne])
  have px : 0 < x := weight_pos _
  obtain ⟨k,hk,hx,hy⟩ := golden_weight px (weight_pos _) (by nlinarith)
    (ten_weight P hs dim eq τ coord nw move) c.some
  obtain ⟨z,pz,hz⟩ := real_perron (C := C) τ
  have yz : y*z = 10 := by
    rw [hz] at vy
    exact_mod_cast (show (y:ℂ)*z = 10 by rw [vy,div_mul_cancel₀ _ (by exact_mod_cast pz.ne')])
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have py : 0 < y := weight_pos _
  have dval : D = (5*k:ℝ)*(3+R)/2 := by
    apply mul_left_cancel₀ px.ne'
    linear_combination xD - 5*(3+R)*hx/2 + 5*sq/2
  have zval : z = (5*k:ℝ)*(3-R)/2 := by
    apply mul_left_cancel₀ py.ne'
    linear_combination yz - 5*(3-R)*hy/2 + 5*sq/2
  refine ⟨τ,k,move,hk,dval,?_,coord⟩
  rw [hz]
  exact_mod_cast (show 15*(k:ℝ) = D+z by rw [dval,zval];ring)

end CatLib.SmallGlobal
