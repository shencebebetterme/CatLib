/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:29:03 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianExtension.Swap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Algebra.Bilinear

/-! # Swap cohomology of a cyclic group -/
@[expose] public section
noncomputable section
namespace CatLib.SwapCohomology
open scoped TensorProduct
open TensorProduct
universe u
variable {B D E : Type u} [AddCommGroup B] [AddCommGroup D] [AddCommGroup E]

variable {n : ℕ} [NeZero n]

theorem cyclic_tensor (t : Square (ZMod n)) :
    LinearMap.mul' ℤ (ZMod n) t ⊗ₜ[ℤ] (1 : ZMod n) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [LinearMap.mul'_apply, mul_comm, show y * x = y.val • x by
      rw [nsmul_eq_mul,ZMod.natCast_zmod_val], smul_tmul, nsmul_eq_mul,
      ZMod.natCast_zmod_val,mul_one]
  | add x y hx hy => rw [map_add,add_tmul,hx,hy]

theorem cyclic_flip (t : Square (ZMod n)) : flip _ t = t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [flip,comm_tmul,← cyclic_tensor (y ⊗ₜ[ℤ] x),LinearMap.mul'_apply,mul_comm,
      ← LinearMap.mul'_apply (R := ℤ),cyclic_tensor]
  | add x y hx hy => rw [map_add,hx,hy]

def coordinate (x : skew (ZMod n)) : torsion (ZMod n) :=
  ⟨LinearMap.mul' ℤ (ZMod n) x.val, by
    change _ + _ = (0 : ZMod n)
    have h : flip _ x.val = -x.val := x.property
    rw [cyclic_flip] at h
    rw [← map_add,show x.val + x.val = 0 from eq_neg_iff_add_eq_zero.mp h,map_zero]⟩

theorem skew_eq (x : skew (ZMod n)) :
    x.val = (coordinate x).val ⊗ₜ[ℤ] (1 : ZMod n) := (cyclic_tensor x.val).symm

def cyclic (n : ℕ) [NeZero n] : H (ZMod n) ≃+ torsion (ZMod n) :=
  let m : skew (ZMod n) →+ torsion (ZMod n) :=
    { toFun := coordinate
      map_zero' := Subtype.ext (map_zero (LinearMap.mul' ℤ (ZMod n)))
      map_add' x y := Subtype.ext (map_add (LinearMap.mul' ℤ (ZMod n)) x.val y.val) }
  let f := QuotientAddGroup.lift (boundary (ZMod n)).range m (by
    rintro _ ⟨x,rfl⟩
    change m (boundary _ x) = 0
    rw [show boundary _ x = 0 from Subtype.ext
      (show x - flip _ x = 0 by rw [cyclic_flip,sub_self]), map_zero])
  AddEquiv.ofBijective f (by
    constructor
    · intro a b
      induction a using QuotientAddGroup.induction_on with | _ x =>
      induction b using QuotientAddGroup.induction_on with | _ y =>
      change coordinate x = coordinate y → _
      intro h
      have e : x = y := Subtype.ext (by rw [skew_eq x,skew_eq y,h])
      rw [e]
    · intro x
      let t : skew (ZMod n) := ⟨x.val ⊗ₜ[ℤ] 1,by
        change flip _ _ = -_
        rw [cyclic_flip,eq_neg_iff_add_eq_zero,← add_tmul,
          show x.val+x.val=0 from x.property,zero_tmul]⟩
      exact ⟨QuotientAddGroup.mk t,Subtype.ext (mul_one x.val)⟩)

end CatLib.SwapCohomology
