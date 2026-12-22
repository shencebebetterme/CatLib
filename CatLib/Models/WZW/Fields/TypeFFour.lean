/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:56:14 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeFOne
public import CatLib.Models.WZW.Fields.Traces

/-! # The exceptional cubic dimension field at F₄ level four -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "N" => 2*F₄.shiftedLevel k
local notation "X" => vector hk
open Real

def generator : ℂ := ((cos (2*π/13) - cos (3*π/13) : ℝ) : ℂ)

theorem trace_eq : 2*generator*v 4^3 = v 4^5+v 4-v 4^6-1 := by
  have h : 2*generator = (v 4^2+(v 4^2)⁻¹)-(v 4^3+(v 4^3)⁻¹) := by
    change _ = (zeta (2*13)^2+(zeta (2*13)^2)⁻¹)-(zeta (2*13)^3+(zeta (2*13)^3)⁻¹)
    rw [cos_trace 13 2,cos_trace 13 3]
    simp [generator,← mul_div_assoc,mul_sub]
  have nz : v 4 ≠ 0 := Complex.exp_ne_zero _
  rw [h]
  field_simp
  ring

theorem cubic :
    (2*generator)^3+(2*generator)^2-4*(2*generator)+1 = 0 ∧
    ((vector (k := 4) (by decide)).qdim : ℂ) = 8-2*(2*generator)-2*(2*generator)^2 := by
  let q := v 4
  let t := 2*generator
  have p : IsPrimitiveRoot q 26 := v_primitive 4
  have neg : q^13 = -1 := half_period
  have nz : q ≠ 0 := Complex.exp_ne_zero _
  have h : q^12-q^11+q^10-q^9+q^8-q^7+q^6-q^5+q^4-q^3+q^2-q+1 = 0 := by
    apply mul_left_cancel₀ (show q+1 ≠ 0 by
      intro e
      have n : q = -1 := eq_neg_of_add_eq_zero_left e
      apply p.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by decide)
      rw [n]; norm_num)
    linear_combination neg
  have tr : t*q^3 = q^5+q-q^6-1 := trace_eq
  constructor
  · change t^3+t^2-4*t+1 = 0
    apply mul_right_cancel₀ (pow_ne_zero 9 nz)
    rw [show (t^3+t^2-4*t+1)*q^9 = (t*q^3)^3+(t*q^3)^2*q^3-4*(t*q^3)*q^6+q^9 by ring,tr]
    linear_combination (-q^6+2*q^5-q^3+2*q-1)*h
  have d : ((vector (k := 4) (by decide)).qdim : ℂ)*q^11 = polynomial q :=
    vector_polynomial (by decide)
  apply mul_right_cancel₀ (pow_ne_zero 11 nz)
  rw [d,show (8-2*t-2*t^2)*q^11 = 8*q^11-2*(t*q^3)*q^8-2*(t*q^3)^2*q^5 by ring,tr]
  unfold polynomial
  linear_combination (q^10+2*q^9+2*q^8+q^7+q^6+4*q^5+q^4+q^3+2*q^2+2*q+1)*h

theorem level_four [Fintype (SimpleClass (W .F₄ 4))] :
    (fusionBasedRingData (C := W .F₄ 4) ℂ).globalFPField = ℚ⟮generator⟯ ∧
    (fusionBasedRingData (C := W .F₄ 4) ℂ).simpleFPField = ℚ⟮generator⟯ := by
  obtain ⟨h,e⟩ := generates (k := 4) (by decide)
  rw [e,h,and_self]
  obtain ⟨c,d⟩ := cubic
  apply le_antisymm
  · rw [d]
    have m := mem_adjoin_simple_self ℚ generator
    have p := mul_mem (show (2 : ℂ) ∈ ℚ⟮generator⟯ by norm_num) m
    exact adjoin_simple_le_iff.mpr (sub_mem (sub_mem (by norm_num) (mul_mem (by norm_num) p))
      (mul_mem (by norm_num) (pow_mem p 2)))
  let x : ℂ := (vector (k := 4) (by decide)).qdim
  have r : (-1+2*x-x^2/4)/2 = generator := by
    unfold x
    rw [d]
    linear_combination -(2*generator+1)/2*c
  refine adjoin_simple_le_iff.mpr ?_
  have m := mem_adjoin_simple_self ℚ x
  rw [← r]
  exact IntermediateField.div_mem _ (sub_mem (add_mem (by norm_num) (mul_mem (by norm_num) m))
    (IntermediateField.div_mem _ (pow_mem m 2) (by norm_num))) (by norm_num)

end CatLib.WZW.TypeF
