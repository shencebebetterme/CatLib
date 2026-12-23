/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:07:53 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumPlane.Bialgebra
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # The antipode on the quantum plane and its square -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumPlane
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {n : ℕ} [NeZero n]
variable (d : Data k n)
local notation "Z" => ZMod n
local notation "M" => (d.m.val : ZMod n)
local notation "χ" => d.phase
local notation "A" => Plane d
local notation "x" => gen d Letter.X
local notation "y" => gen d Letter.Y
local notation "g" => gen d Letter.G

open TensorProduct Letter
open scoped TensorProduct
local notation "T" => torus d

theorem x_torus (i : ZMod n) : x * T i = χ (-i) • (T i * x) := by
  rw [torus_x,smul_smul,← phase_add,neg_add_cancel,phase_zero,one_smul]

theorem y_torus (i : ZMod n) : y * T i = χ (M*i) • (T i * y) := by
  rw [torus_y,smul_smul,← phase_add,add_neg_cancel,phase_zero,one_smul]

omit [NeZero n] in
private theorem nil_neg (a b : A) {w : k} (e : b*a = w • (a*b)) (h : b^n = 0) :
    (-(a*b))^n = 0 := by
  have aux (t : ℕ) : ∃ c : k, (-(a*b))^t = c • (a^t * b^t) := by
    induction t with
    | zero => exact ⟨1,by simp⟩
    | succ t ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨-(c*w^t),?_⟩
      rw [pow_succ,hc,mul_neg (c • (a^t*b^t)) (a*b),smul_mul_assoc,← mul_assoc,mul_assoc _ (b^t),
        pow_mul e,mul_smul_comm,smul_mul_assoc,smul_smul,neg_smul (c*w^t) (a^(t+1) * b^(t+1)),
        ← mul_assoc,← pow_succ,mul_assoc,← pow_succ]
  obtain ⟨c,hc⟩ := aux n
  rw [hc,h,mul_zero,smul_zero]

def inverse : Letter → A
  | X => -(T (-1) * x)
  | Y => -(T (-M) * y)
  | G => T (-1)

def opposite (i : Letter) : (Plane d)ᵐᵒᵖ := MulOpposite.op (inverse d i)

theorem opposite_laws : Laws d (opposite d) := by
  constructor <;> apply MulOpposite.unop_injective <;>
    simp only [opposite,inverse,MulOpposite.unop_mul,MulOpposite.unop_op,
      MulOpposite.unop_smul,MulOpposite.unop_pow,MulOpposite.unop_zero,MulOpposite.unop_one]
  · exact nil_neg d _ _ (x_torus d _) (laws d).xn
  · exact nil_neg d _ _ (y_torus d _) (laws d).yn
  · rw [torus_pow,ZMod.natCast_self,mul_zero,torus_zero]
  · rw [neg_mul (T (-1)*x) _,mul_neg (T (-1)) _,smul_neg,mul_assoc,x_torus,neg_neg,mul_smul_comm]
  · rw [neg_mul (T (-M)*y) _,mul_neg (T (-1)) _,smul_neg,mul_assoc,y_torus,mul_neg_one,mul_smul_comm,
      ← mul_assoc,← mul_assoc,← torus_add,← torus_add,add_comm]
  · rw [neg_mul_neg (T (-1)*x) _,neg_mul_neg (T (-M)*y) _,← mul_assoc,mul_assoc _ x,x_torus,neg_neg,
      mul_smul_comm,smul_mul_assoc,← mul_assoc,← torus_add,mul_assoc,
      ← mul_assoc (T (-M)*y),mul_assoc _ y,y_torus,mul_neg_one,
      mul_smul_comm,smul_mul_assoc,← mul_assoc (T (-M)),← torus_add,mul_assoc,
      (laws d).yx,mul_smul_comm,smul_smul (χ (-M)),← phase_add,neg_add_cancel,phase_zero,one_smul,add_comm]

def antiHom : A →ₐ[k] (Plane d)ᵐᵒᵖ := lift d _ (opposite_laws d)

theorem antiHom_gen (i : Letter) : antiHom d (gen d i) = MulOpposite.op (inverse d i) :=
  lift_gen d _ _ _

theorem antiHom_torus (i : ZMod n) : antiHom d (T i) = MulOpposite.op (T (-i)) := by
  unfold torus
  rw [map_pow,antiHom_gen,inverse,← MulOpposite.op_pow,torus_pow,
    ZMod.natCast_zmod_val,neg_one_mul]
  rfl

omit [NeZero n] in
theorem adjoin : Algebra.adjoin k (Set.range (gen d)) = ⊤ := by
  apply top_unique
  intro a _
  let U := Algebra.adjoin k (Set.range (gen d))
  exact generator_induction d (fun b => b ∈ U) U.one_mem (fun _ _ => U.add_mem)
    (fun r _ => U.toSubmodule.smul_mem r)
    (fun l _ => U.mul_mem (Algebra.subset_adjoin ⟨l,rfl⟩)) a

instance hopf : HopfAlgebra k A := by
  refine HopfAlgebra.ofAntipodeOfAdjoin (antiHom d) (adjoin d) ?_ ?_
  · rintro _ ⟨i,rfl⟩
    cases i <;> simp only [comul_gen,counit_gen,delta,epsilon,map_add,
      LinearMap.rTensor_tmul,LinearMap.mul'_apply,LinearMap.comp_apply,
      AlgHom.toLinearMap_apply,antiHom_gen,antiHom_torus,Algebra.linearMap_apply,
      map_one,map_zero,inverse]
    · change -(T (-1) * x) * 1 + T (-1) * x = 0
      rw [mul_one,neg_add_cancel]
    · change -(T (-M) * y) * 1 + T (-M) * y = 0
      rw [mul_one,neg_add_cancel]
    · change T (-1) * g = 1
      rw [← torus_one d,← torus_add,neg_add_cancel,torus_zero]
  · rintro _ ⟨i,rfl⟩
    cases i <;> simp only [comul_gen,counit_gen,delta,epsilon,map_add,
      LinearMap.lTensor_tmul,LinearMap.mul'_apply,LinearMap.comp_apply,
      AlgHom.toLinearMap_apply,antiHom_gen,Algebra.linearMap_apply,
      map_one,map_zero,inverse]
    · change x * 1 + g * -(T (-1) * x) = 0
      rw [mul_one,mul_neg g _,← mul_assoc,← torus_one d,← torus_add,add_neg_cancel,torus_zero,
        one_mul,add_neg_cancel]
    · change y * 1 + T M * -(T (-M) * y) = 0
      rw [mul_one,mul_neg (T M) _,← mul_assoc,← torus_add,add_neg_cancel,torus_zero,one_mul,add_neg_cancel]
    · change g * T (-1) = 1
      rw [← torus_one d,← torus_add,add_neg_cancel,torus_zero]

open HopfAlgebra

@[simp] theorem antipode_gen (i : Letter) : antipode k (gen d i) = inverse d i :=
  congrArg MulOpposite.unop (antiHom_gen d i)

@[simp] theorem antipode_torus (i : ZMod n) : antipode k (T i) = T (-i) :=
  congrArg MulOpposite.unop (antiHom_torus d i)

local notation "S" => antipode k («A» := Plane d)

theorem square_x : S (S x) = χ (-1) • x := by
  rw [antipode_gen,inverse,map_neg,antipode_mul_antidistrib,antipode_gen,inverse,
    antipode_torus,neg_neg,neg_mul (T (-1)*x) _,neg_neg,mul_assoc,x_torus,
    mul_smul_comm,← mul_assoc,← torus_add,neg_add_cancel,torus_zero,one_mul]

theorem square_y : S (S y) = χ (M*M) • y := by
  rw [antipode_gen,inverse,map_neg,antipode_mul_antidistrib,antipode_gen,inverse,
    antipode_torus,neg_neg,neg_mul (T (-M)*y) _,neg_neg,mul_assoc,y_torus,
    mul_smul_comm,← mul_assoc,← torus_add,neg_add_cancel,torus_zero,one_mul]

theorem square_mon (i j r : ZMod n) :
    (S ^ 2) (mon d i j r) = χ (-i + M*M*j) • mon d i j r := by
  have aux (a : A) (w : k) (e : S (S a) = w • a) (t : ℕ) :
      S (S (a^t)) = w^t • a^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ,antipode_mul_antidistrib,antipode_mul_antidistrib,ih,e,
        smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ]
  rw [pow_two,Module.End.mul_apply]
  change S (S (x^i.val * y^j.val * T r)) = _ • (x^i.val * y^j.val * T r)
  simp only [antipode_mul_antidistrib,antipode_torus,neg_neg,aux x _ (square_x d),
    aux y _ (square_y d),smul_mul_assoc,mul_smul_comm,smul_smul,phase_pow,
    ZMod.natCast_zmod_val,neg_one_mul,← phase_add]
  rw [add_comm]

end CatLib.QuantumPlane
