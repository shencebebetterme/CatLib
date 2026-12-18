/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:57:51 +08:00
-/
module

public import CatLib.GroupTheory.CubicMultiplier.Coprime

/-! # Coordinates on the last congruence kernel at three -/

@[expose] public section
noncomputable section
namespace CatLib.CubicMultiplier
open Subgroup Matrix CongruenceProjection
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false

open MulAut

variable {m : ℕ}

def jet (m : ℕ) (a b c : ZMod (3*m)) : Matrix (Fin 2) (Fin 2) (ZMod (3*m)) :=
  !![1-m*c, m*(a+c); -m*(b+c), 1+m*c]

theorem step_zero (m : ℕ) : 3 * (m : ZMod (3*m)) = 0 := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (3*m)

theorem step_sq (h : 3 ∣ m) : (m : ZMod (3*m))^2 = 0 := by
  rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,sq]
  exact mul_dvd_mul h dvd_rfl

theorem jet_zero (m : ℕ) : jet m 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jet]

theorem jet_mul (h : 3 ∣ m) (a b c i j k : ZMod (3*m)) :
    jet m a b c * jet m i j k = jet m (a+i) (b+j) (c+k) := by
  have e := step_sq h
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [jet,Matrix.mul_apply,Fin.sum_univ_two] <;> grind

theorem jet_pow (h : 3 ∣ m) (a b c : ZMod (3*m)) (n : ℕ) :
    jet m a b c ^ n = jet m (a*n) (b*n) (c*n) := by
  induction n with
  | zero => simp [jet_zero]
  | succ n ih => rw [pow_succ,ih,jet_mul h]; simp [mul_add]

def first (m : ℕ) := upper (m : ZMod (3*m))
def second (m : ℕ) := conj (inversion (ZMod (3*m))) (first m)
def third (m : ℕ) := conj (upper 1) (second m)
def fourth (m : ℕ) := conj (upper 1) (third m)

theorem first_val (m : ℕ) : (first m).val = jet m 1 0 0 := by
  simp [first,upper,jet]

theorem second_val (m : ℕ) : (second m).val = jet m 0 1 0 := by
  let s := inversion (ZMod (3*m))
  have e : second m * s = s * first m := by simp [second,conj_apply,s,mul_assoc]
  have key := congrArg Subtype.val e
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,first_val] at key
  apply (Matrix.isUnit_iff_isUnit_det s.val |>.mpr (by rw [s.property];exact isUnit_one)).mul_right_cancel
  rw [key]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [s,inversion,jet,Matrix.mul_apply,Fin.sum_univ_two]

theorem third_val (m : ℕ) : (third m).val = jet m 0 0 1 := by
  let t := upper (1 : ZMod (3*m))
  have e : third m * t = t * second m := by simp [third,conj_apply,t,mul_assoc]
  have key := congrArg Subtype.val e
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,second_val] at key
  apply (Matrix.isUnit_iff_isUnit_det t.val |>.mpr (by rw [t.property];exact isUnit_one)).mul_right_cancel
  rw [key]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [t,upper,jet,Matrix.mul_apply,Fin.sum_univ_two]; ring

theorem fourth_val (m : ℕ) : (fourth m).val = jet m (-1) (-1) (-1) := by
  let t := upper (1 : ZMod (3*m))
  have e : fourth m * t = t * third m := by simp [fourth,conj_apply,t,mul_assoc]
  have key := congrArg Subtype.val e
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,third_val] at key
  apply (Matrix.isUnit_iff_isUnit_det t.val |>.mpr (by rw [t.property];exact isUnit_one)).mul_right_cancel
  rw [key]
  have hz := step_zero m
  ext i j
  fin_cases i <;> fin_cases j <;> simp [t,upper,jet,Matrix.mul_apply,Fin.sum_univ_two] <;> grind

theorem first_commute (h : 3 ∣ m) : Commute (first m) (second m) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul,first_val,second_val,jet_mul h,zero_add,add_zero]

theorem four_product (h : 3 ∣ m) : first m * second m * third m * fourth m = 1 := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul,first_val,second_val,third_val,fourth_val,
    jet_mul h,zero_add,add_zero,add_neg_cancel,jet_zero,Matrix.SpecialLinearGroup.coe_one]

theorem product_val (h : 3 ∣ m) (a b c : ℕ) :
    (first m^a * second m^b * third m^c).val = jet m a b c := by
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_pow,
    first_val,second_val,third_val,jet_pow h,jet_mul h,zero_mul,one_mul,zero_add,add_zero]

theorem jet_independent [NeZero m] {a b c : ℕ} (e : jet m a b c = 1) :
    3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c := by
  have hz (n : ℕ) : (m : ZMod (3*m)) * n = 0 ↔ 3 ∣ n := by
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,mul_comm 3]
    exact Nat.mul_dvd_mul_iff_left (NeZero.pos m)
  have h₁ := congrFun (congrFun e 1) 1
  have h₂ := congrFun (congrFun e 0) 1
  have h₃ := congrFun (congrFun e 1) 0
  simp [jet] at h₁ h₂ h₃
  rw [← hz,← hz,← hz]
  exact ⟨by grind,by grind,h₁⟩

abbrev down (m : ℕ) := reduce (dvd_mul_left m 3)

theorem reduce_entry (x : SL(2,ZMod (3*m))) (i j : Fin 2) :
    down m x i j = ZMod.castHom (dvd_mul_left m 3) (ZMod m) (x i j) := rfl

theorem jet_kernel (h : 3 ∣ m) (a b c : ℕ) :
    down m (first m^a * second m^b * third m^c) = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.map_apply_coe,product_val h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jet]

theorem kernel_jet [NeZero m] (h : 3 ∣ m) (x : SL(2,ZMod (3*m))) (hx : down m x = 1) :
    ∃ a b c : ℕ, x = first m^a * second m^b * third m^c := by
  let f := ZMod.castHom (dvd_mul_left m 3) (ZMod m)
  have entries (i j : Fin 2) : ∃ r : ZMod (3*m), x i j = (1 : Matrix (Fin 2) (Fin 2)
      (ZMod (3*m))) i j + m*r := by
    let y := x i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod (3*m))) i j
    have hy : f y = 0 := by
      unfold y
      rw [map_sub,show f (x i j) = _ from (reduce_entry x i j).symm,hx]
      simp [Matrix.one_apply,apply_ite f]
    have hd : m ∣ y.val := by
      rw [← ZMod.natCast_eq_zero_iff,← map_natCast f,ZMod.natCast_zmod_val,hy]
    obtain ⟨r,hr⟩ := hd
    refine ⟨r,?_⟩
    rw [← Nat.cast_mul,← hr,ZMod.natCast_zmod_val]
    unfold y
    ring
  obtain ⟨a,ha⟩ := entries 0 0
  obtain ⟨b,hb⟩ := entries 0 1
  obtain ⟨c,hc⟩ := entries 1 0
  obtain ⟨d,hd⟩ := entries 1 1
  simp at ha hb hc hd
  have det := x.property
  rw [Matrix.det_fin_two,ha,hb,hc,hd] at det
  have hs := step_sq h
  refine ⟨(b-d).val,(-c-d).val,d.val,?_⟩
  apply Subtype.ext
  rw [product_val h,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jet,ha,hb,hc,hd]; grind

end CatLib.CubicMultiplier
