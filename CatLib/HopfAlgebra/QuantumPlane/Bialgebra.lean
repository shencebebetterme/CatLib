/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:06:50 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumPlane.Binomial
public import Mathlib.RingTheory.Bialgebra.Basic

/-! # Coproduct and counit of H(ω,m) -/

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

def torus (i : ZMod n) : A := g^i.val

open TensorProduct Letter
open scoped TensorProduct
local notation "T" => torus d

omit [NeZero n] in
@[simp] theorem torus_zero : T 0 = 1 := by simp [torus]

omit [NeZero n] in
theorem torus_nat (i : ℕ) : T (i : ZMod n) = g^i := by
  rw [torus,ZMod.val_natCast]
  exact (pow_eq_pow_mod _ (laws d).gn).symm

omit [NeZero n] in
theorem torus_one : T 1 = g := by simpa using torus_nat d 1

theorem torus_add (i j : ZMod n) : T (i+j) = T i * T j := by
  rw [torus,torus,torus,ZMod.val_add,← pow_add]
  exact (pow_eq_pow_mod _ (laws d).gn).symm

theorem torus_pow (i : ZMod n) (t : ℕ) : T i ^ t = T (i*t) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ,ih,Nat.cast_succ,mul_add,mul_one,torus_add]

theorem torus_comm (i : ZMod n) : T i * g = g * T i := by
  rw [← torus_one d,← torus_add,← torus_add,add_comm]

theorem torus_x (i : ZMod n) : T i * x = χ i • (x * T i) := by
  rw [torus,pow_mul (laws d).gx,phase_pow,ZMod.natCast_zmod_val,one_mul]

theorem torus_y (i : ZMod n) : T i * y = χ (-(M*i)) • (y * T i) := by
  rw [torus,pow_mul (laws d).gy,phase_pow,ZMod.natCast_zmod_val,neg_mul]

theorem phase_root {i : ZMod n} (h : IsUnit i) : IsPrimitiveRoot (χ i) n where
  pow_eq_one := by rw [phase_pow,ZMod.natCast_self,mul_zero,phase_zero]
  dvd_of_pow_eq_one t ht := by
    rw [phase_pow,phase_eq_one] at ht
    exact (ZMod.natCast_eq_zero_iff t n).mp (h.mul_right_inj.mp (ht.trans (mul_zero i).symm))

def delta : Letter → A ⊗[k] A
  | X => x ⊗ₜ[k] 1 + g ⊗ₜ[k] x
  | Y => y ⊗ₜ[k] 1 + T M ⊗ₜ[k] y
  | G => g ⊗ₜ[k] g

private theorem skew_nil (a b : A) (w : k) (hw : IsPrimitiveRoot w n)
    (h : b * a = w • (a * b)) (hn : a^n = 0) :
    (a ⊗ₜ[k] 1 + b ⊗ₜ[k] a)^n = 0 := by
  rw [add_pow_root (a := a ⊗ₜ[k] (1 : A)) (b := b ⊗ₜ[k] a) hw]
  · simp [Algebra.TensorProduct.tmul_pow,hn]
  · simp only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul,h,smul_tmul']

theorem delta_laws : Laws d (delta d) where
  xn := skew_nil d x g _ (phase_root d isUnit_one) (laws d).gx (laws d).xn
  yn := skew_nil d y (T M) _ (phase_root d (d.m.isUnit.mul d.m.isUnit).neg)
    (torus_y d M) (laws d).yn
  gn := by simp [delta,Algebra.TensorProduct.tmul_pow,(laws d).gn,Algebra.TensorProduct.one_def]
  gx := by
    simp only [delta,mul_add,add_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul,
      (laws d).gx,smul_tmul',tmul_smul,smul_add]
  gy := by
    simp only [delta,mul_add,add_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul,
      (laws d).gy,smul_tmul',tmul_smul,smul_add,torus_comm]
  yx := by
    simp only [delta,mul_add,add_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul,
      (laws d).yx,(laws d).gy,torus_x,torus_comm,smul_tmul',tmul_smul,smul_add,smul_smul]
    rw [← phase_add,add_neg_cancel,phase_zero,one_smul]
    abel

def coproduct : A →ₐ[k] A ⊗[k] A := lift d _ (delta_laws d)
@[simp] theorem coproduct_gen (i : Letter) : coproduct d (gen d i) = delta d i :=
  lift_gen d _ _ _

def epsilon : Letter → k
  | X | Y => 0
  | G => 1

def augmentation : A →ₐ[k] k := lift d epsilon (by
  constructor <;> simp [epsilon,zero_pow (NeZero.ne n)])

@[simp] theorem augmentation_gen (i : Letter) : augmentation d (gen d i) = epsilon i :=
  lift_gen d _ _ _

@[simp] theorem coproduct_torus (i : ZMod n) :
    coproduct d (T i) = T i ⊗ₜ[k] T i := by
  rw [torus,map_pow,coproduct_gen,delta,Algebra.TensorProduct.tmul_pow]

@[simp] theorem augmentation_torus (i : ZMod n) : augmentation d (T i) = 1 := by
  rw [torus,map_pow,augmentation_gen,epsilon,one_pow]

instance bialgebra : Bialgebra k A := by
  refine Bialgebra.ofAlgHom (coproduct d) (augmentation d) ?_ ?_ ?_
  · apply hom_ext (B := A ⊗[k] (A ⊗[k] A)) d
    intro i
    cases i <;> simp only [AlgHom.comp_apply,delta,coproduct_gen,map_add,coproduct_torus,
      Algebra.TensorProduct.map_tmul,map_one,AlgHom.id_apply,
      Algebra.TensorProduct.one_def,add_tmul,tmul_add] <;> try rfl
  · apply hom_ext (B := k ⊗[k] A) d
    intro i
    cases i <;> simp only [AlgHom.comp_apply,coproduct_gen,delta,map_add,
      Algebra.TensorProduct.map_tmul,map_one,AlgHom.id_apply,augmentation_gen,epsilon,
      augmentation_torus,zero_tmul,zero_add] <;> rfl
  · apply hom_ext (B := A ⊗[k] k) d
    intro i
    cases i <;> simp only [AlgHom.comp_apply,coproduct_gen,delta,map_add,
      Algebra.TensorProduct.map_tmul,map_one,AlgHom.id_apply,augmentation_gen,epsilon,
      tmul_zero,add_zero] <;> rfl

@[simp] theorem comul_gen (i : Letter) :
    Coalgebra.comul (R := k) (gen d i) = delta d i := coproduct_gen d i

@[simp] theorem counit_gen (i : Letter) :
    Coalgebra.counit (R := k) (gen d i) = epsilon i := augmentation_gen d i

end CatLib.QuantumPlane
