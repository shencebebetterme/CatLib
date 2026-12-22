/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:00:20 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Spectrum
public import CatLib.LinearAlgebra.ScottSupport
public import CatLib.LinearAlgebra.ScottSix

/-! # Removing the seventh-root channels of the braid action

Write A for a braid generator and D for the half-twist. Scott's inequality
produces a nonzero intertwiner killing channel 1. The determinant on its
image rules out channels 3 and 4 as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open Module LinearMap
open scoped Classical
set_option maxHeartbeats 1200000
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

structure Braid (V : Type*) [AddCommGroup V] [Module ℂ V] where
  b : Basis I ℂ V
  A : V ≃ₗ[ℂ] V
  D : V ≃ₗ[ℂ] V
  z : I → ℂ
  eig : ∀ i, A (b i) = z i • b i
  sq : ∀ i, z i^2 = phase i
  tr : ∑ i, (dim i : ℂ)*z i = dim 5
  half : D.toLinearMap^2 = 1
  cube : (D.toLinearMap*A.toLinearMap)^3 = 1
  row : ∀ i, b.coord 0 (D (b i)) ≠ 0
  col : b.coord 1 (D (b 0)) ≠ 0

namespace Braid
variable (p : Braid V)

theorem unique (i : I) (n : i ≠ 0) (m : i ≠ 5) (j : I)
    (h : p.z j = p.z i) : j = i :=
  single n m j (by rw [←p.sq,←p.sq,h])

theorem large :
    2 ≤ finrank ℂ (ker (Scott.diff p.A) ⊓ ker (Scott.diff p.D) : Submodule ℂ _) := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_basis p.b
  obtain ⟨a,h,z⟩ := spectrum_of_trace p.z p.sq p.tr
  have e : LinearMap.det p.A.toLinearMap = -a*ω := by
    rw [Scott.det p.b _ p.z p.eig,z,spectrum_det h]
  have d := congrArg LinearMap.det p.half
  have t := congrArg LinearMap.det p.cube
  rw [map_pow,map_one] at d
  rw [map_pow,map_mul,e,mul_pow,map_one] at t
  refine Scott.common p.b p.z p.A p.D p.eig ?_ p.half p.cube ?_ ω third_sum
  · rcases h with rfl|rfl
    · left; rw [z]; rfl
    · right
      rw [neg_neg,one_mul,primitive_three.pow_eq_one,mul_one,pow_succ,d,one_mul] at t
      exact t
  · change LinearMap.det (p.D.toLinearMap*p.A.toLinearMap) ≠ 1
    intro g
    apply third_ne
    have l := congrArg (·^2) g
    simp only [map_mul,e,mul_pow,neg_sq,d,one_pow,one_mul] at l
    rcases h with rfl|rfl <;> simpa using l

theorem sixth_eig (i) : (p.A.toLinearMap^6) (p.b i) = ζ^(index i).val • p.b i := by
  have h : Module.End.HasEigenvector p.A.toLinearMap (p.z i) (p.b i) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (p.eig i),p.b.ne_zero i⟩
  rw [h.pow_apply,show 6=2*3 from rfl,pow_mul,p.sq,sixth_phase]

theorem reduced :
    ∃ f : End ℂ V, f ≠ 0 ∧ p.A.toLinearMap*f = f*p.A.toLinearMap ∧
      p.D.toLinearMap*f = f*p.D.toLinearMap ∧
      f (p.b 1) = 0 ∧ f (p.b 3) = 0 ∧ f (p.b 4) = 0 := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_basis p.b
  obtain ⟨f,n,a,r,k⟩ := Scott.kill p.b p.A p.D p.z p.eig 1
    (p.unique 1 (by decide) (by decide)) p.large
  refine ⟨f,n,a,r,k,?_⟩
  have s (i : I) (h : ζ^(index i).val ≠ 1) : ∃ c : ℂ, f (p.b i) = c • p.b i := by
    have m : i ≠ 0 := by rintro rfl; exact h (pow_zero ζ)
    have l : i ≠ 5 := by rintro rfl; exact h (pow_zero ζ)
    exact ⟨_,Scott.simple_line p.b _ _ p.z p.eig a i (p.unique i m l)⟩
  have d := Scott.support_det p.b _ _ f p.half p.cube a r _ p.sixth_eig s
  norm_num [Fin.prod_univ_succ,index,Matrix.cons_val,k] at d
  by_cases g : f (p.b 3) = 0 <;> by_cases l : f (p.b 4) = 0
  · exact ⟨g,l⟩
  · simp only [g,l,ite_true,ite_false] at d
    exact False.elim (primitive_seven.pow_ne_one_of_pos_of_lt (by decide : 5 ≠ 0)
      (by decide) d)
  · simp only [g,l,ite_true,ite_false] at d
    exact False.elim (primitive_seven.pow_ne_one_of_pos_of_lt (by decide : 3 ≠ 0)
      (by decide) d)
  · simp only [g,l,ite_false] at d
    rw [←pow_add,show 3+5 = 7+1 from rfl,pow_succ,primitive_seven.pow_eq_one,one_mul] at d
    exact False.elim (primitive_seven.ne_one (by decide) d)

end Braid
end CatLib.WZW.ExceptionalThree
