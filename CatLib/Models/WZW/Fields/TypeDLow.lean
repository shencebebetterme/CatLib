/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:53:08 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeDHalfSpin
public import CatLib.Models.WZW.Fields.RootProducts

/-! # Type D spinor and vector dimensions at levels one and two -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
local notation "T" => D n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Bool × Fin n
local notation "X" => vector hn hk
local notation "U" => spinNode hn true
local notation "V" => spinNode hn false
local notation "P" => spin hn hk true

local notation "H" => halfStep hn k

theorem half_spin (s : Bool) : ((spin hn hk s).qdim : ℂ) =
    ∏ j ∈ range (n-1), ((H)^(j+1) + ((H)^(j+1))⁻¹) := by
  have d := combined_qdim hn hk
  rw [Fintype.sum_bool,← Finset.prod_range (fun j => (H)^j + ((H)^j)⁻¹)] at d
  have e (f : ℕ → ℂ) : (∏ j ∈ range n, f j) = (∏ j ∈ range (n-1), f (j+1)) * f 0 := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [prod_range_succ']
  have g : (P).qdim = (spin hn hk false).qdim := spin_dimension hn hk true
  rw [e,pow_zero,inv_one,← g] at d
  cases s
  · rw [← g]
    linear_combination d / 2
  linear_combination d / 2

theorem half_spin_sq (s : Bool) : ((spin hn hk s).qdim : ℂ)^2 =
    ∏ j ∈ range (n-1), ((1+v hn k^(j+1)) * (1+(v hn k^(j+1))⁻¹)) := by
  rw [half_spin,← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  rw [← halfStep_sq,← pow_mul,mul_comm 2,pow_mul]
  have nz : (H)^(j+1) ≠ 0 := pow_ne_zero _ (halfStep_ne_zero hn k)
  generalize (H)^(j+1) = x at *
  field_simp
  ring

theorem spin_one (s : Bool) : (spin hn (k := 1) le_rfl s).qdim = 1 := by
  have h := v_primitive hn 1
  rw [show (T).shiftedLevel 1 = n-1+(n-1)+1 by rw [shiftedLevel,dualCoxeter_D]; omega] at h
  have d := half_spin_sq hn (k := 1) le_rfl s
  rw [odd_product h,← Complex.ofReal_pow,← Complex.ofReal_one] at d
  exact (sq_eq_one_iff.mp (Complex.ofReal_injective d)).resolve_right
    (ne_of_gt ((by norm_num : (-1 : ℝ) < 0).trans (Weight.qdim_pos _)))

theorem spin_two (s : Bool) : (spin hn (k := 2) (by decide) s).qdim = √(n : ℝ) := by
  have h := v_primitive hn 2
  rw [show (T).shiftedLevel 2 = n-1+1+(n-1)+1 by rw [shiftedLevel,dualCoxeter_D]; omega] at h
  have d := half_spin_sq hn (k := 2) (by decide) s
  rw [even_product h,← Complex.ofReal_pow,← Nat.cast_succ,show (n-1).succ = n by omega,
    ← Complex.ofReal_natCast] at d
  rw [← Complex.ofReal_injective d,Real.sqrt_sq (Weight.qdim_pos _).le]

theorem vector_one : (vector hn (k := 1) le_rfl).qdim = 1 := by
  rw [vector_qdim,show (T).shiftedLevel 1 = 2*n-1 by rw [shiftedLevel,dualCoxeter_D]; omega,
    mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast (by omega : 2*n-1 ≠ 0)),sin_pi,
    zero_div,zero_add]

theorem vector_two : (vector hn (k := 2) (by decide)).qdim = 2 := by
  have p := sin_pos hn (k := 2)
  have e : (T).shiftedLevel 2 = 2*n := by rw [shiftedLevel,dualCoxeter_D]; omega
  rw [e] at p
  rw [vector_qdim,e,Nat.cast_sub (by omega),Nat.cast_one,sub_mul,one_mul,sub_div,
    mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast (by omega : 2*n ≠ 0)),
    sin_pi_sub,div_self p.ne',one_add_one_eq_two]

end CatLib.WZW.TypeD
