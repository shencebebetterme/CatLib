/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:40:48 +08:00
-/
module

public import CatLib.Topology.LensSpace.Sphere
public import CatLib.Topology.LensSpace.Polar

/-! # Zero surgery gives the product of the circle and the two-sphere -/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace.Geometry
open Metric Set Topology
open scoped Classical


def spherePoint (z : Disk) : TwoSphere :=
  ⟨(2 * (height z:ℂ) * z.val,2 * ‖z.val‖^2 - 1),by
    simp only [norm_mul,norm_height,Complex.norm_ofNat,mul_pow,sq_height]
    ring⟩

theorem spherePoint_eq (z w : Disk) :
    spherePoint z = spherePoint w ↔ z = w ∨ (‖z.val‖ = 1 ∧ ‖w.val‖ = 1) := by
  rw [Subtype.ext_iff]
  simp only [spherePoint,Prod.mk.injEq]
  constructor
  · rintro ⟨e,h⟩
    have v : ‖z.val‖ = ‖w.val‖ := by nlinarith [norm_nonneg z.val,norm_nonneg w.val]
    by_cases hz : height z = 0
    · exact .inr ⟨(height_zero _).mp hz,v.symm.trans ((height_zero _).mp hz)⟩
    rw [show height w = height z by unfold height; rw [v]] at e
    exact .inl (Subtype.ext (mul_left_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hz)) e))
  rintro (rfl|⟨a,b⟩)
  · exact ⟨rfl,rfl⟩
  simp [a,b,(height_zero _).mpr a,(height_zero _).mpr b]

theorem spherePoint_onto : Function.Surjective spherePoint := by
  rintro ⟨⟨z,y⟩,h⟩
  change ‖z‖^2 + y^2 = 1 at h
  have l : -1 ≤ y := by nlinarith [sq_nonneg ‖z‖]
  have u : y ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
  let r : Rad := ⟨Real.sqrt ((y+1)/2),Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (by linarith)⟩
  let a := Circle.exp (Complex.arg z)
  let w := polar r a
  have sr : r.val ^ 2 = (y+1)/2 := Real.sq_sqrt (by linarith)
  have sh := sq_height w
  have rw' : ‖w.val‖ = r.val := radius _ _
  rw [rw',sr] at sh
  have v : 2 * height w * r.val = ‖z‖ := by
    have p : 0 ≤ 2 * height w * r.val :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) r.property.1
    have t : (2 * height w * r.val)^2 = ‖z‖^2 := by
      rw [mul_pow,mul_pow,sh,sr]
      nlinarith
    nlinarith [norm_nonneg z]
  refine ⟨w,Subtype.ext (Prod.ext ?_ ?_)⟩
  · change 2 * (height w:ℂ) * ((r.val:ℂ) * a) = z
    rw [← mul_assoc,show 2*(height w:ℂ)*r.val = (‖z‖ : ℂ) by exact_mod_cast v]
    exact Complex.norm_mul_exp_arg_mul_I z
  change 2 * ‖w.val‖^2 - 1 = y
  rw [rw',sr]
  ring

def productMap (p : Solid) : Circle × TwoSphere := (p.2,spherePoint p.1)

theorem product_fibers (p q : Solid) :
    productMap p = productMap q ↔ project 0 p = project 0 q := by
  rw [fibers]
  simp only [productMap,Prod.mk.injEq,spherePoint_eq,pow_zero,one_div,inv_inj,Circle.coe_inj,
    show p = q ↔ p.1 = q.1 ∧ p.2 = q.2 from Prod.ext_iff]
  tauto

def zero : Space 0 ≃ₜ Circle × TwoSphere :=
  identify 0 productMap (by unfold productMap spherePoint height; fun_prop)
    (by
      rintro ⟨t,v⟩
      obtain ⟨z,rfl⟩ := spherePoint_onto v
      exact ⟨(z,t),rfl⟩) product_fibers

end CatLib.LensSpace.Geometry
