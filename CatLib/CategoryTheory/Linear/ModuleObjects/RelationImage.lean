/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:52:26 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.RelationTensor

/-! # A relation lifts from the center exactly when it is trivial
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v

namespace Relations
variable {k : Type u} [CommRing k] {n : ℕ} (c : Fin n → k)
variable {A : Type*} [Ring A] [Algebra k A]

open scoped TensorProduct

def combination (b : Fin n → k) (h : ∑ i, c i * b i = 0) : Subalgebra.center k (Test c) :=
  ⟨∑ i, b i • v c i, Subalgebra.mem_center_iff.mpr fun a => by
    apply sub_eq_zero.mp
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, commutator_v, smul_smul]
    have e : ∑ i, b i * (c i * (coordinates c a).2.1) = 0 := by
      simp_rw [← mul_assoc, mul_comm (b _) (c _), ← Finset.sum_mul, h, zero_mul]
    rw [← Finset.sum_smul, e, zero_smul]⟩

theorem image_iff (x : Fin n → A) :
    element c x ∈ Set.range (inclusion k (Test c) A) ↔ Module.IsTrivialRelation c x := by
  constructor
  · rintro ⟨y, h⟩
    exact trivial_of_image c y h
  · rintro ⟨m,b,y,h,e⟩
    refine ⟨∑ j, (combination c (fun i => b i j) (e j)) ⊗ₜ[k] y j, ?_⟩
    simp only [element, map_sum, inclusion_tmul, combination, TensorProduct.sum_tmul,
      TensorProduct.smul_tmul (b _ _), h, TensorProduct.tmul_sum]
    exact Finset.sum_comm

theorem trivial_of_surjective
    (h : Function.Surjective (fromCenter k (Test c) A))
    {x : Fin n → A} (e : ∑ i, c i • x i = 0) : Module.IsTrivialRelation c x := by
  obtain ⟨y, hy⟩ := h ⟨_, element_mem c e⟩
  exact trivial_of_image c y (congrArg Subtype.val hy)

end Relations

end CatLib.ModuleObjects
