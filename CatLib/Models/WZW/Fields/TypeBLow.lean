/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:00:24 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeBFields
public import CatLib.Models.WZW.Fields.TypeBProducts

/-! # Low-level dimensions in type B -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => B n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Bool × Fin n
local notation "X" => vector hn hk
local notation "U" => spinNode hn
local notation "P" => spin hn hk

local notation "H" => halfStep hn k
local notation "R" => zeta (4*κ)

theorem spin_sq : ((P).qdim : ℂ)^2 =
    ∏ j ∈ range n, ((1+(H)^(2*j+1)) * (1+((H)^(2*j+1))⁻¹)) := by
  rw [spin_qdim,← prod_pow,Finset.prod_range (fun j =>
    ((1+(H)^(2*j+1)) * (1+((H)^(2*j+1))⁻¹)))]
  refine prod_congr rfl fun j _ => ?_
  rw [← quarter_sq,← pow_mul,mul_comm 2 (2*j.val+1),pow_mul]
  have nz : (R)^(2*j.val+1) ≠ 0 := pow_ne_zero _ (quarter_ne_zero hn)
  generalize (R)^(2*j.val+1) = x at *
  field_simp
  ring

theorem spin_one : (spin hn (k := 1) le_rfl).qdim = √2 := by
  have h := halfStep_primitive hn 1
  rw [show (T).shiftedLevel 1 = 2*n by rw [shiftedLevel,dualCoxeter_B]; omega] at h
  have d := spin_sq hn (k := 1) le_rfl
  rw [spin_even_product (by omega) h,← Complex.ofReal_pow,← Complex.ofReal_ofNat] at d
  rw [← Complex.ofReal_injective d,Real.sqrt_sq (Weight.qdim_pos _).le]

theorem spin_two : (spin hn (k := 2) (by decide)).qdim = √(2*n+1 : ℝ) := by
  have h := halfStep_primitive hn 2
  rw [show (T).shiftedLevel 2 = 2*n+1 by rw [shiftedLevel,dualCoxeter_B]; omega] at h
  have d := spin_sq hn (k := 2) (by decide)
  rw [spin_odd_product h] at d
  have e : (spin hn (k := 2) (by decide)).qdim ^ 2 = 2*(n : ℝ)+1 := by exact_mod_cast d
  rw [← e,Real.sqrt_sq (Weight.qdim_pos _).le]

theorem vector_one : (vector hn (k := 1) le_rfl).qdim = 1 := by
  rw [vector_qdim,show (T).shiftedLevel 1 = 2*n by rw [shiftedLevel,dualCoxeter_B]; omega,
    mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast (by omega : 2*n ≠ 0)),sin_pi,
    zero_div,zero_add]

theorem vector_two : (vector hn (k := 2) (by decide)).qdim = 2 := by
  have p := sin_pos hn (k := 2)
  have e : (T).shiftedLevel 2 = 2*n+1 := by rw [shiftedLevel,dualCoxeter_B]; omega
  have t : ((2*n : ℕ) : ℝ) = ((T).shiftedLevel 2 : ℝ) - 1 := by rw [e]; push_cast; ring
  have nz : ((T).shiftedLevel 2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((T).shiftedLevel_pos 2).ne'
  rw [vector_qdim,t,sub_mul,one_mul,sub_div,mul_comm,mul_div_cancel_right₀ _ nz,
    sin_pi_sub,div_self p.ne',one_add_one_eq_two]

end CatLib.WZW.TypeB
