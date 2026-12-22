/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:21:46 +08:00
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! # Homomorphisms out of quaternion and dihedral groups by generators -/

@[expose] public section
noncomputable section
namespace CatLib.InversionPair
variable {E : Type*} [Group E] {m : ℕ} [NeZero m] {u x : E}

theorem add (p : u^m=1) (i j : ZMod m) : u^(i+j).val = u^i.val * u^j.val := by
  rw [ZMod.val_add,← pow_eq_pow_mod _ p,pow_add]

theorem sub (p : u^m=1) (i j : ZMod m) : u^(j-i).val = (u^i.val)⁻¹ * u^j.val := by
  apply mul_left_cancel (a := u^i.val)
  rw [← add p,add_sub_cancel,mul_inv_cancel_left]

theorem cross (r : MulAut.conj x u = u⁻¹) (i : ℕ) : u^i*x=x*(u^i)⁻¹ := by
  have h : MulAut.conj x (u^i)⁻¹ = u^i := by rw [map_inv,map_pow,r,inv_pow,inv_inv]
  rw [MulAut.conj_apply] at h
  exact ((mul_inv_eq_iff_eq_mul).mp h).symm

open QuaternionGroup in
def quaternion {n : ℕ} [NeZero n] (p : u^(2*n)=1) (s : x^2=u^n)
    (r : MulAut.conj x u = u⁻¹) : QuaternionGroup n →* E :=
  MonoidHom.mk' (fun g => match g with
    | a i => u^i.val
    | xa i => x*u^i.val) <| by
    rintro (i|i) (j|j)
    · exact add p i j
    · change x*u^(j-i).val = u^i.val*(x*u^j.val)
      rw [sub p,← mul_assoc,← cross r,mul_assoc]
    · change x*u^(i+j).val = x*u^i.val*u^j.val
      rw [add p,mul_assoc]
    · change u^((n : ZMod (2*n))+j-i).val = x*u^i.val*(x*u^j.val)
      rw [add_sub_assoc,add p,sub p,ZMod.val_natCast,← pow_eq_pow_mod _ p,← s,sq,
        mul_assoc x (u^i.val),← mul_assoc (u^i.val),cross r]
      simp only [mul_assoc]

open DihedralGroup in
def dihedral (p : u^m=1) (s : x^2=1) (rel : MulAut.conj x u = u⁻¹) :
    DihedralGroup m →* E :=
  MonoidHom.mk' (fun g => match g with
    | r i => u^i.val
    | sr i => x*u^i.val) <| by
    rintro (i|i) (j|j)
    · exact add p i j
    · change x*u^(j-i).val = u^i.val*(x*u^j.val)
      rw [sub p,← mul_assoc,← cross rel,mul_assoc]
    · change x*u^(i+j).val = x*u^i.val*u^j.val
      rw [add p,mul_assoc]
    · change u^(j-i).val = x*u^i.val*(x*u^j.val)
      rw [sub p,mul_assoc x (u^i.val),← mul_assoc (u^i.val),cross rel,
        mul_assoc x ((u^i.val)⁻¹),← mul_assoc,← sq,s,one_mul]

end CatLib.InversionPair