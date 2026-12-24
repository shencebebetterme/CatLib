/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:07:23 +08:00
-/
module

public import CatLib.LinearAlgebra.PositiveSlice
public import CatLib.LinearAlgebra.SchattenBasic

/-! # Product of finite positive traces

An orthonormal basis for the right trace writes the value on a
square as a sum of values on squares. In particular, the product
trace is faithful.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder TensorProduct
open TensorProduct Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

def tensorTrace (t : A →ₗ[ℂ] ℂ) (u : B →ₗ[ℂ] ℂ) : A ⊗[ℂ] B →ₗ[ℂ] ℂ :=
  t.comp (traceSlice A u)

theorem tensorTrace_tmul (t : A →ₗ[ℂ] ℂ) (u : B →ₗ[ℂ] ℂ) (x : A) (y : B) :
    tensorTrace t u (x ⊗ₜ[ℂ] y) = t x * u y := by
  rw [tensorTrace,LinearMap.comp_apply,traceSlice_tmul,map_smul,smul_eq_mul,mul_comm]

namespace IsPositiveTrace
variable [StarRing A] [StarModule ℂ A] [StarRing B] [StarModule ℂ B]
    {t : A →ₗ[ℂ] ℂ} {u : B →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) (hu : IsPositiveTrace u)

theorem on_basis [FiniteDimensional ℂ A] (ht : IsPositiveTrace t) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ A)) ℂ A, ∀ i j,
      t (star (b i) * b j) = if i = j then 1 else 0 := by
  let core := ht.traceInner (LinearMap.id : A →ₗ[ℂ] A) Function.injective_id
  let : NormedAddCommGroup A := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ A := InnerProductSpace.ofCore core.toCore
  let b := stdOrthonormalBasis ℂ A
  exact ⟨b.toBasis,fun i j => b.inner_eq_ite i j⟩


theorem tensor_cyclic (ht : IsPositiveTrace t) (hu : IsPositiveTrace u) (x y : A ⊗[ℂ] B) : tensorTrace t u (x*y) = tensorTrace t u (y*x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
        tensorTrace_tmul,tensorTrace_tmul,ht.1,hu.1]
    | add x y h k => rw [mul_add,add_mul,map_add,map_add,h,k]
  | add x y h k => rw [mul_add,add_mul,map_add,map_add,h,k]

include ht hu

theorem tensor_star (x : A ⊗[ℂ] B) :
    tensorTrace t u (star x) = star (tensorTrace t u x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rw [star_tmul,tensorTrace_tmul,tensorTrace_tmul,ht.2.1,hu.2.1,star_mul']
  | add x y h k => rw [star_add,map_add,map_add,h,k,star_add]

theorem tensor [FiniteDimensional ℂ B] : IsPositiveTrace (tensorTrace t u) := by
  refine ⟨ht.tensor_cyclic hu,ht.tensor_star hu,?_⟩
  intro x nx
  obtain ⟨b,hb⟩ := hu.on_basis
  obtain ⟨v,e⟩ := exists_right_coordinates b x
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact nx (by simp [e,h])
  have a : 0 < ∑ i, t (star (v i)*v i) := by
    apply sum_pos' (fun j _ => ht.square_nonneg _)
    refine ⟨i,mem_univ _,?_⟩
    obtain ⟨r,p,k⟩ := ht.2.2 _ hi
    rw [ht.1,k]
    exact Complex.zero_lt_real.mpr p
  rw [ht.tensor_cyclic hu x,e,tensorTrace,LinearMap.comp_apply]
  simp only [star_sum,sum_mul,mul_sum,star_tmul,Algebra.TensorProduct.tmul_mul_tmul,map_sum,
    traceSlice_tmul,hb,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_univ,ite_true]
  exact ⟨_,(Complex.pos_iff.mp a).1,Complex.ext rfl (Complex.pos_iff.mp a).2.symm⟩

theorem tmul_ne_zero {x : A} {y : B} (nx : x ≠ 0) (ny : y ≠ 0) : x ⊗ₜ[ℂ] y ≠ 0 := by
  obtain ⟨r,p,h⟩ := ht.2.2 x nx
  obtain ⟨s,q,k⟩ := hu.2.2 y ny
  have e : tensorTrace t u ((x ⊗ₜ[ℂ] y) * star (x ⊗ₜ[ℂ] y)) = (r*s : ℝ) := by
    rw [star_tmul,Algebra.TensorProduct.tmul_mul_tmul,tensorTrace_tmul,h,k,Complex.ofReal_mul]
  intro z
  rw [z,zero_mul,map_zero] at e
  exact (Complex.ofReal_ne_zero.mpr (mul_pos p q).ne') e.symm

end IsPositiveTrace
end CatLib
