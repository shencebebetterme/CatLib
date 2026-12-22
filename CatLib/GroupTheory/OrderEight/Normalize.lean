/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:20:51 +08:00
-/
module

public import CatLib.GroupTheory.ExtensionH2
public import CatLib.GroupTheory.ScalarTransfer

/-! # Lifting an inversion relation through a scalar extension -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarCocycle
open ExtensionH2
variable {A E G : Type} [CommGroup A] [Group E] [Group G] [RootableBy A ℕ]
variable (S : GroupExtension A E G) (h : HasAction 1 S)
local notation "p" => GroupExtension.rightHom S

include h in
theorem central_root (e : E) (he : p e = 1) :
    ∃ b : E, p b = 1 ∧ b ∈ Subgroup.center E ∧ b^2=e := by
  have r : e ∈ S.inl.range := by rw [S.range_inl_eq_ker_rightHom]; exact he
  obtain ⟨x,rfl⟩ := r
  obtain ⟨a,ha⟩ := RootableBy.surjective_pow A ℕ (by decide : (2 : ℕ) ≠ 0) x
  change a^2 = x at ha
  have i : S.inl a ∈ S.inl.range := ⟨a,rfl⟩
  refine ⟨S.inl a,?_,(hasAction_one_iff S).mp h i,by rw [← map_pow,ha]⟩
  rwa [S.range_inl_eq_ker_rightHom] at i

include h in
theorem lift_inversion {U X : E} (rel : p X * p U * (p X)⁻¹ = (p U)⁻¹) :
    ∃ V : E, p V = p U ∧ MulAut.conj X V = V⁻¹ := by
  obtain ⟨b,hb,c,t⟩ := central_root S h (U⁻¹ * (MulAut.conj X U)⁻¹)
    (by rw [MulAut.conj_apply,map_mul,map_inv,map_inv,map_mul,map_mul,map_inv,rel,
      inv_inv,inv_mul_cancel])
  refine ⟨b*U,by rw [map_mul,hb,one_mul],?_⟩
  have d : MulAut.conj X b = b := by
    rw [MulAut.conj_apply,Subgroup.mem_center_iff.mp c X,mul_inv_cancel_right]
  rw [map_mul,d,mul_inv_rev,Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ c) U⁻¹]
  apply mul_left_cancel (a := b)
  rw [← mul_assoc,← sq,t,inv_mul_cancel_right,← mul_assoc,mul_inv_cancel,one_mul]

include h in
theorem lift_pair {U X : E} (rel : p X * p U * (p X)⁻¹ = (p U)⁻¹)
    (m n : ℕ) (s : (p X)^2 = (p U)^n) (c : ∀ V, p V = p U → Commute X (V^m)) :
    ∃ V Y : E, p V = p U ∧ p Y = p X ∧ V^(2*m)=1 ∧ Y^2=V^n ∧ MulAut.conj Y V=V⁻¹ := by
  obtain ⟨V,v,r⟩ := lift_inversion S h rel
  have i : V^m = (V^m)⁻¹ := by
    have a : MulAut.conj X (V^m) = V^m := by
      rw [MulAut.conj_apply,(c V v).eq,mul_inv_cancel_right]
    exact a.symm.trans (by rw [map_pow,r,inv_pow])
  have power : V^(2*m) = 1 := by
    rw [two_mul,pow_add,← div_inv_eq_mul,← i,div_self']
  obtain ⟨b,hb,cb,t⟩ := central_root S h (V^n * (X^2)⁻¹)
    (by rw [map_mul,map_inv,map_pow,map_pow,v,s,mul_inv_cancel])
  refine ⟨V,b*X,v,by rw [map_mul,hb,one_mul],power,?_,?_⟩
  · have a : Commute b X := (Subgroup.mem_center_iff.mp cb X).symm
    rw [a.mul_pow,t,inv_mul_cancel_right]
  · rw [map_mul,MulAut.mul_apply,r,MulAut.conj_apply,
      ← Subgroup.mem_center_iff.mp cb V⁻¹,mul_inv_cancel_right]

end CatLib.ScalarCocycle