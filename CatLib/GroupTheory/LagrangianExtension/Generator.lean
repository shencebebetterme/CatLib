/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:44:34 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianExtension.Additive
public import CatLib.GroupTheory.LagrangianExtension.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Computing the swap class by a generator of any finite cyclic group -/
@[expose] public section
noncomputable section
namespace CatLib.SwapCohomology
open scoped TensorProduct
open TensorProduct
universe u
variable {B D E : Type*} [AddCommGroup B] [AddCommGroup D] [AddCommGroup E]

def transport (e : B ≃+ D) : H B ≃+ H D where
  toFun := induced e.toAddMonoidHom
  invFun := induced e.symm.toAddMonoidHom
  left_inv x := by
    rw [← induced_comp,show e.symm.toAddMonoidHom.comp e.toAddMonoidHom = AddMonoidHom.id _ from
      AddMonoidHom.ext e.symm_apply_apply,induced_id]
    rfl
  right_inv x := by
    rw [← induced_comp,show e.toAddMonoidHom.comp e.symm.toAddMonoidHom = AddMonoidHom.id _ from
      AddMonoidHom.ext e.apply_symm_apply,induced_id]
    rfl
  map_add' := map_add _

def torsionEquiv (e : B ≃+ D) : torsion B ≃+ torsion D where
  toFun x := ⟨e x.val,show e x.val + e x.val = 0 by
    rw [← map_add,show x.val+x.val=0 from x.property,map_zero]⟩
  invFun x := ⟨e.symm x.val,show e.symm x.val + e.symm x.val = 0 by
    rw [← map_add,show x.val+x.val=0 from x.property,map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (e.map_add x.val y.val)

variable [Finite B] {g : B} (hg : ∀ x, x ∈ AddSubgroup.zmultiples g)

def generator : torsion B ≃+ H B :=
  let e := zmodAddEquivOfGenerator hg (rfl : Nat.card B = Nat.card B)
  ((torsionEquiv e).symm.trans (cyclic (Nat.card B)).symm).trans (transport e)

theorem generator_tensor (x : torsion B) :
    ∃ t : skew B, t.val = x.val ⊗ₜ[ℤ] g ∧ generator hg x = QuotientAddGroup.mk t := by
  let e := zmodAddEquivOfGenerator hg (rfl : Nat.card B = Nat.card B)
  let y := (torsionEquiv e).symm x
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective ((cyclic (Nat.card B)).symm y)
  have c : coordinate t = y := by
    change cyclic (Nat.card B) (QuotientAddGroup.mk t) = y
    rw [ht,AddEquiv.apply_symm_apply]
  refine ⟨skewMap e.toAddMonoidHom t,?_,?_⟩
  · change squareMap e.toAddMonoidHom t.val = _
    rw [skew_eq t,c,squareMap_tmul]
    change e (e.symm x.val) ⊗ₜ[ℤ] e 1 = _
    rw [e.apply_symm_apply,zmodAddEquivOfGenerator_apply_one]
  · exact congrArg (transport e) ht.symm

variable [Finite D] {d : D} (hd : ∀ x, x ∈ AddSubgroup.zmultiples d)

theorem generator_map (f : B →+ D) (n : ℤ) (h : f g = n • d)
    (x : torsion B) (y : torsion D) (e : y.val = n • f x.val) :
    induced f (generator hg x) = generator hd y := by
  obtain ⟨t,a,b⟩ := generator_tensor hg x
  obtain ⟨s,u,v⟩ := generator_tensor hd y
  have eq : skewMap f t = s := by
    apply Subtype.ext
    change squareMap f t.val = _
    rw [a,u,squareMap_tmul,h,e,smul_tmul]
  rw [b,v,← eq]
  rfl

end CatLib.SwapCohomology
