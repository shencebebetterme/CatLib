/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:03:13 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceDensity
public import Mathlib.Algebra.Star.TensorProduct

/-! # Positivity of finite-dimensional trace slices

An orthonormal basis for the second trace writes the slice of a
square as a sum of squares. A faithful positive trace on the first
algebra then supplies a single square root in that algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped ComplexOrder Classical TensorProduct
open TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A B : Type*} [Fintype I] [Ring A] [Algebra ℂ A]
  [Ring B] [Algebra ℂ B]

def traceSlice (A : Type*) [Ring A] [Algebra ℂ A] (t : B →ₗ[ℂ] ℂ) :
    A ⊗[ℂ] B →ₗ[ℂ] A :=
  (TensorProduct.rid ℂ A).toLinearMap.comp (t.lTensor A)

theorem traceSlice_tmul (t : B →ₗ[ℂ] ℂ) (x : A) (y : B) :
    traceSlice A t (x ⊗ₜ[ℂ] y) = t y • x := by simp [traceSlice]

theorem exists_right_coordinates (b : Module.Basis I ℂ B) (v : A ⊗[ℂ] B) :
    ∃ x : I → A, v = ∑ i, x i ⊗ₜ[ℂ] b i := by
  induction v using TensorProduct.inductionOn with
  | tmul a c =>
    refine ⟨fun i => b.repr c i • a,?_⟩
    simp only [smul_tmul,← tmul_sum,b.sum_repr c]
  | add u v hu hv =>
    obtain ⟨x,rfl⟩ := hu
    obtain ⟨y,rfl⟩ := hv
    exact ⟨fun i => x i + y i,by simp only [add_tmul,Finset.sum_add_distrib]⟩

variable [StarRing A] [StarModule ℂ A] [StarRing B] [StarModule ℂ B]

theorem traceSlice_square {t : B →ₗ[ℂ] ℂ} (b : Module.Basis I ℂ B)
    (h : ∀ i j, t (star (b i) * b j) = if i = j then 1 else 0) (v : A ⊗[ℂ] B) :
    ∃ x : I → A, traceSlice A t (star v * v) = ∑ i, star (x i) * x i := by
  obtain ⟨x,rfl⟩ := exists_right_coordinates b v
  refine ⟨x,?_⟩
  simp only [star_sum,TensorProduct.star_tmul,Finset.sum_mul,Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul,map_sum,traceSlice_tmul,h,ite_smul,
    one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

namespace IsPositiveTrace
variable [FiniteDimensional ℂ A] {s : A →ₗ[ℂ] ℂ} (hs : IsPositiveTrace s)
include hs

theorem square_sum (x : I → A) : ∃ z : A, ∑ i, star (x i) * x i = star z * z := by
  apply hs.square_of_tests
  · simp only [star_sum,star_mul,star_star]
  intro a
  rw [Finset.sum_mul,map_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [← mul_assoc,hs.1,mul_assoc,← mul_assoc (star a),← star_mul]
  exact hs.square_nonneg _

theorem traceSlice_positive {t : B →ₗ[ℂ] ℂ} (b : Module.Basis I ℂ B)
    (h : ∀ i j, t (star (b i) * b j) = if i = j then 1 else 0) (v : A ⊗[ℂ] B) :
    ∃ z : A, traceSlice A t (star v * v) = star z * z := by
  obtain ⟨x,e⟩ := traceSlice_square b h v
  rw [e]
  exact hs.square_sum x

end IsPositiveTrace
end CatLib
