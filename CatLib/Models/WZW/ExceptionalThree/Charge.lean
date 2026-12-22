/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:33:57 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Induction
public import CatLib.FusionCategory.Witt.DimensionThree
public import CatLib.FusionCategory.Witt.ChargeInvariant

/-! # The exceptional Gauss sum from the trace of the self-braiding -/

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
local instance : Fintype (SimpleClass S) := SimpleClass.fintype ℂ S

theorem gauss : ribbonGaussSum R = (2+δ:ℂ)*(1+2*ω^2) := by
  have e := eigen_trace
  rw [show eigen = spectrum 1 from channels.some.braid.positive] at e
  rw [ribbonGaussSum,←Equiv.sum_comp labels]
  simp_rw [twist_scalar,ribbon_dim]
  norm_num [Fin.sum_univ_succ,dim,spectrum,phase,Matrix.cons_val] at e ⊢
  linear_combination -(δ:ℂ)*e + (δ:ℂ)*(2+δ)*third_sum

def ξ := (1+2*ω)/((‖1+2*ω‖:ℝ):ℂ)

theorem normalize (z : ℂ) {t : ℝ} (h : 0 < t) :
    (t:ℂ)*z / (‖(t:ℂ)*z‖:ℂ) = z / (‖z‖:ℂ) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,Complex.ofReal_mul,
    mul_div_mul_left _ _ (by exact_mod_cast h.ne')]

theorem third_conj : conj ω = ω^2 := by
  rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one primitive_three.pow_eq_one
    (by decide))]
  apply inv_eq_of_mul_eq_one_right
  simpa [pow_succ',pow_two,mul_assoc] using primitive_three.pow_eq_one

theorem charge : multiplicativeCentralCharge R = conj ξ := by
  rw [multiplicativeCentralCharge,gauss,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_add,
    normalize _ (by unfold δ; positivity),ξ,map_div₀,Complex.conj_ofReal,
    ← Complex.norm_conj (1+2*ω)]
  simp [third_conj,map_ofNat]

abbrev ambient := Witt.ofCategory ℂ S nd
abbrev loc := ambient.condense A₁.X etale
abbrev inherited := LocalModules.ribbon ℂ A₁.X etale R (positiveRibbon.twist_eq_id etale)

theorem loc_positive : PositiveRibbon inherited :=
  LocalModules.positiveRibbon A₁.X etale positiveRibbon

theorem loc_charge [Fintype (SimpleClass Local)] :
    multiplicativeCentralCharge inherited = conj ξ :=
  (Witt.charge_local (X:=ambient) A₁.X etale positiveRibbon).trans charge

end CatLib.WZW.ExceptionalThree
