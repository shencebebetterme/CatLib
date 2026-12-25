/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:07:25 +08:00
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-! # An integral square-zero algebra and the kernel of multiplication

Let `A = ℤ[x]/(2x,x²)`. The kernel of `A ⊗ Aᵐᵒᵖ → A` is killed by
two. Its quotient detected by `x ⊗ 1 - 1 ⊗ x` is nonzero.
-/

@[expose] public section
noncomputable section
namespace CatLib.Enveloping.SquareZero
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped TensorProduct
open TrivSqZeroExt

scoped instance : Module ℤᵐᵒᵖ (ZMod 2) :=
  Module.compHom (ZMod 2) (RingEquiv.toOpposite ℤ).symm.toRingHom

scoped instance : IsCentralScalar ℤ (ZMod 2) where
  op_smul_eq_smul _ _ := rfl

abbrev A := TrivSqZeroExt ℤ (ZMod 2)
abbrev R := A ⊗[ℤ] Aᵐᵒᵖ

def scalar : A →ₐ[ℤ] ℤ := TrivSqZeroExt.fstHom ℤ ℤ (ZMod 2)
def sectionMap : ℤ →ₐ[ℤ] A := (TrivSqZeroExt.inlHom ℤ (ZMod 2)).toIntAlgHom

def un : Aᵐᵒᵖ →ₐ[ℤ] A := (AlgEquiv.toOpposite ℤ A).symm.toAlgHom

def product : R →ₐ[ℤ] A :=
  Algebra.TensorProduct.lift (AlgHom.id ℤ A) un (fun _ _ => Commute.all _ _)

def part : R →ₐ[ℤ] A :=
  Algebra.TensorProduct.lift (AlgHom.id ℤ A) (sectionMap.comp (scalar.comp un))
    (fun _ _ => Commute.all _ _)

def aug : R →ₐ[ℤ] ℤ := scalar.comp product

theorem product_tmul (a : A) (b : Aᵐᵒᵖ) :
    product (a ⊗ₜ[ℤ] b) = a * b.unop := rfl

theorem part_tmul (a : A) (b : Aᵐᵒᵖ) :
    part (a ⊗ₜ[ℤ] b) = a * inl b.unop.fst := rfl

theorem part_fst (r : R) : (part r).fst = aug r := by
  induction r using TensorProduct.inductionOn with
  | tmul a b => exact fst_mul a (inl b.unop.fst)
  | add a b ha hb => rw [map_add, map_add, fst_add, ha, hb]

theorem double_scalar (a : A) : (2 : ℤ) • a = (2 * a.fst) • (1 : A) := by
  apply TrivSqZeroExt.ext
  · simp [zsmul_eq_mul]
  · rw [snd_smul, snd_smul, snd_one, smul_zero]
    rw [zsmul_eq_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]

def firstSlot : A →ₐ[ℤ] R := Algebra.TensorProduct.includeLeft
theorem double (r : R) : (2 : ℤ) • r = (2 : ℤ) • firstSlot (product r) := by
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    change _ = (2 : ℤ) • ((a * b.unop) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ))
    have hb : (2 : ℤ) • b = (2 * b.unop.fst) • (1 : Aᵐᵒᵖ) :=
      congrArg MulOpposite.op (double_scalar b.unop)
    rw [← TensorProduct.tmul_smul, hb, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul' (2 : ℤ), ← mul_smul_comm, double_scalar,
      mul_smul_comm, mul_one, TensorProduct.smul_tmul']
  | add a b ha hb => rw [map_add, map_add, smul_add, smul_add, ha, hb]

/-- The infinitesimal generator and its difference in the two tensor factors. -/
def x : A := inr 1
def dx : R := (x ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ)) - ((1 : A) ⊗ₜ[ℤ] MulOpposite.op x)

theorem product_dx : product dx = 0 := by
  change product (_ - _) = _
  rw [map_sub, product_tmul, product_tmul, MulOpposite.unop_one, MulOpposite.unop_op,
    mul_one, one_mul, sub_self]

theorem part_dx : part dx = x := by
  rw [dx, map_sub, part_tmul, part_tmul, MulOpposite.unop_one, MulOpposite.unop_op,
    fst_one, inl_one, mul_one, one_mul, show x.fst = 0 from rfl, inl_zero, sub_zero]

theorem killed (r : R) (h : product r = 0) : (2 : ℤ) • r = 0 := by
  rw [double, h, map_zero, smul_zero]

theorem part_mul (r y : R) (hy : product y = 0) :
    (part (r*y)).snd = aug r • (part y).snd := by
  rw [map_mul, snd_mul, part_fst, part_fst,
    show aug y = 0 from (congrArg scalar hy).trans (map_zero scalar),
    MulOpposite.op_zero, zero_smul, add_zero]

end CatLib.Enveloping.SquareZero
