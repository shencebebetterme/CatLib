/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:58:47 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumPlane.Monomials
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The PBW basis of H(ω,m) via three weighted shifts -/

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

open Module
open scoped Classical
namespace Shifts
section
variable {V : Type*} [AddCommGroup V] [Module k V]
  (f : Module.End k V) (v : ZMod n → V) (w : k)

omit [NeZero n] in
theorem walk (h : ∀ i, f (v i) = w • up k i • v (i+1)) (j : ℕ) (hj : j < n) :
    (f^j) (v 0) = w^j • v j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ne : (j : ZMod n) + 1 ≠ 0 := by
      rw [← Nat.cast_succ,ne_eq,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hj
    rw [pow_succ',Module.End.mul_apply,ih (by omega),map_smul,h,up,ite_eq_right ne,
      one_smul,smul_smul,pow_succ,Nat.cast_succ]

theorem stop (nw : w ≠ 0) (h : ∀ i, f (v i) = w • up k i • v (i+1)) (i : ZMod n) :
    (f^n) (v i) = 0 := by
  have hn := NeZero.pos n
  have hz : (f^n) (v 0) = 0 := by
    have he : ((n-1 : ℕ) : ZMod n) + 1 = 0 := by
      rw [← Nat.cast_one (R := ZMod n),← Nat.cast_add,Nat.sub_add_cancel hn,ZMod.natCast_self]
    have eq : f^n = f * f^(n-1) := by rw [← pow_succ',Nat.sub_add_cancel hn]
    rw [eq,Module.End.mul_apply,walk f v w h _ (by omega),map_smul,h,up,
      ite_eq_left he,zero_smul,smul_zero,smul_zero]
  have e := walk f v w h i.val i.val_lt
  rw [ZMod.natCast_zmod_val] at e
  apply (smul_right_injective V (pow_ne_zero i.val nw))
  dsimp only
  rw [smul_zero,← map_smul,← e,← Module.End.mul_apply,← pow_add,add_comm,pow_add,
    Module.End.mul_apply,hz,map_zero]

omit [NeZero n] in
theorem cycle (h : ∀ i, f (v i) = w • v (i+1)) (i : ZMod n) (j : ℕ) :
    (f^j) (v i) = w^j • v (i+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,ih,map_smul,h,smul_smul,pow_succ,Nat.cast_succ,add_assoc]

end

local notation "B" => Pi.basisFun k (Index n)
local notation "E" => Module.End k (Index n → k)

def shift : Letter → E
  | .X => (B).constr k fun p => up k p.1 • (B) (p.1+1,p.2)
  | .Y => (B).constr k fun p => χ (M*p.1) • up k p.2.1 • (B) (p.1,p.2.1+1,p.2.2)
  | .G => (B).constr k fun p => χ (p.1-M*p.2.1) • (B) (p.1,p.2.1,p.2.2+1)

open Letter
@[simp] theorem X_apply (i j r : ZMod n) :
    shift d X ((B) (i,j,r)) = up k i • (B) (i+1,j,r) := by simp only [shift,Basis.constr_basis]
@[simp] theorem Y_apply (i j r : ZMod n) :
    shift d Y ((B) (i,j,r)) = χ (M*i) • up k j • (B) (i,j+1,r) := by simp only [shift,Basis.constr_basis]
@[simp] theorem G_apply (i j r : ZMod n) :
    shift d G ((B) (i,j,r)) = χ (i-M*j) • (B) (i,j,r+1) := by simp only [shift,Basis.constr_basis]

theorem relations : Laws d (shift d) where
  xn := by
    apply (B).ext
    rintro ⟨i,j,r⟩
    exact stop _ (fun a => (B) (a,j,r)) 1 one_ne_zero
      (fun a => by rw [one_smul]; exact X_apply d a j r) i
  yn := by
    apply (B).ext
    rintro ⟨i,j,r⟩
    exact stop _ (fun a => (B) (i,a,r)) _ (phase_ne d (M*i)) (Y_apply d i · r) j
  gn := by
    apply (B).ext
    rintro ⟨i,j,r⟩
    have e := cycle (shift d G) (fun a => (B) (i,j,a)) _ (G_apply d i j) r n
    rw [phase_pow,ZMod.natCast_self,mul_zero,phase_zero,one_smul,add_zero] at e
    exact e
  gx := by
    apply (B).ext
    rintro ⟨i,j,r⟩
    simp only [Module.End.mul_apply,LinearMap.smul_apply,X_apply,G_apply,map_smul,smul_smul]
    rw [show i+1-M*j = 1+(i-M*j) by ring,phase_add]
    congr 1
    ring
  gy := by
    apply (B).ext
    rintro ⟨i,j,r⟩
    simp only [Module.End.mul_apply,LinearMap.smul_apply,Y_apply,G_apply,map_smul,smul_smul]
    rw [show i-M*(j+1) = -M+(i-M*j) by ring,phase_add d (-M)]
    congr 1
    ring
  yx := by
    apply (B).ext
    rintro ⟨i,j,r⟩
    simp only [Module.End.mul_apply,LinearMap.smul_apply,X_apply,Y_apply,map_smul,smul_smul]
    rw [mul_add,mul_one,phase_add]
    congr 1
    ring

def rep : A →ₐ[k] E := lift d _ (relations d)

theorem vacuum (i j r : ZMod n) : rep d (mon d i j r) ((B) (0,0,0)) = (B) (i,j,r) := by
  have ex := walk (shift d X) (fun a => (B) (a,j,r)) 1
    (fun a => by rw [one_smul]; exact X_apply d a j r) i.val i.val_lt
  have ey := walk (shift d Y) (fun a => (B) (0,a,r)) _ (Y_apply d 0 · r) j.val j.val_lt
  have eg := cycle (shift d G) (fun a => (B) (0,0,a)) _ (G_apply d 0 0) 0 r.val
  simp only [ZMod.natCast_zmod_val,mul_zero,sub_zero,zero_add,phase_zero,one_pow,one_smul] at ex ey eg
  simp only [rep,mon,map_mul,map_pow,lift_gen,Module.End.mul_apply,eg,ey,ex]

theorem independent : LinearIndependent k (normal d) := by
  let f := (LinearMap.applyₗ (R := k) ((B) (0,0,0))) ∘ₗ (rep d).toLinearMap
  apply LinearIndependent.of_comp f
  rw [show f ∘ normal d = ⇑(B) from funext fun p => vacuum d p.1 p.2.1 p.2.2]
  exact (B).linearIndependent

end Shifts

def basis : Basis (Index n) k (Plane d) := Basis.mk (Shifts.independent d) (span_normal d).ge

@[simp] theorem basis_apply (p : Index n) : basis d p = normal d p := Basis.mk_apply _ _ _

instance : FiniteDimensional k (Plane d) := Module.Finite.of_basis (basis d)

end CatLib.QuantumPlane
