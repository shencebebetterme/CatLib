/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:52:07 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.RelationCenter
public import CatLib.CategoryTheory.Linear.ModuleObjects.TensorCentralizer
public import Mathlib.RingTheory.Flat.EquationalCriterion

/-! # A relation becomes a centralizer element after tensoring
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

def element (x : Fin n → A) : Test c ⊗[k] A := ∑ i, v c i ⊗ₜ[k] x i

def extract (i : Fin n) : Test c ⊗[k] A →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap.comp ((coeff c i).rTensor A)

theorem extract_tmul (i : Fin n) (b : Test c) (y : A) :
    extract c i (b ⊗ₜ[k] y) = coeff c i b • y := rfl

theorem extract_element (i : Fin n) (x : Fin n → A) :
    extract c i (element c x) = x i := by
  simp [element, extract_tmul, coeff_v, ite_smul]

theorem element_mem {x : Fin n → A} (h : ∑ i, c i • x i = 0) :
    element c x ∈ centralizer k (Test c) A := by
  apply (mem_centralizer _ _ _ _).mpr
  intro a
  apply sub_eq_zero.mp
  rw [element, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    ← TensorProduct.sub_tmul, commutator_v]
  simp_rw [TensorProduct.smul_tmul (c _)]
  rw [← TensorProduct.tmul_sum, h, TensorProduct.tmul_zero]

theorem trivial_of_image {x : Fin n → A} (y : Subalgebra.center k (Test c) ⊗[k] A)
    (hy : inclusion k (Test c) A y = element c x) : Module.IsTrivialRelation c x := by
  classical
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset y
  let e := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, fun i j => coeff c i (e j).val.1.val,
    fun j => (e j).val.2, fun i => ?_, fun j => center_relation c (e j).val.1⟩
  rw [← extract_element c i x, ← hy, ← Finset.sum_coe_sort, ← e.sum_comp]
  simp only [map_sum, inclusion_tmul, extract_tmul]

end Relations

end CatLib.ModuleObjects
