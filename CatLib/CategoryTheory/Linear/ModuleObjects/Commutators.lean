/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:38:10 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.TensorCentralizer
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Basic

/-! # Commutation with a finite generating family after tensoring
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
  {A : Type*} [Ring A] [Algebra k A]

open scoped TensorProduct
variable (k) {n : ℕ} (v : Fin n → K)

/-- Commutators with the given finite family. -/
def test : K →ₗ[k] Fin n → K :=
  LinearMap.pi fun i => LinearMap.mulLeft k (v i) - LinearMap.mulRight k (v i)

theorem test_eq (x : K) (i : Fin n) : test k v x i = v i * x - x * v i := rfl

theorem exact_test (h : Submodule.span k (Set.range v) = ⊤) :
    Function.Exact (Subalgebra.center k K).val.toLinearMap (test k v) := by
  intro x
  constructor
  · intro e
    have c (i : Fin n) : v i * x = x * v i := sub_eq_zero.mp (congrFun e i)
    refine ⟨⟨x, Subalgebra.mem_center_iff.mpr fun a => ?_⟩,rfl⟩
    obtain ⟨b,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
      (show a ∈ Submodule.span k (Set.range v) by rw [h]; exact Submodule.mem_top)
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, c]
  · rintro ⟨a,rfl⟩
    exact funext fun i => sub_eq_zero.mpr (Subalgebra.mem_center_iff.mp a.property (v i))

theorem test_tensor (x : K ⊗[k] A) (i : Fin n) :
    TensorProduct.piLeft k A (fun _ => K) ((test k v).rTensor A x) i =
      (v i ⊗ₜ[k] (1 : A)) * x - x * (v i ⊗ₜ[k] (1 : A)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← TensorProduct.sub_tmul]
    rfl
  | add x y hx hy =>
    rw [map_add, map_add, Pi.add_apply, hx, hy, mul_add, add_mul]
    abel

theorem test_eq_zero (x : centralizer k K A) : (test k v).rTensor A x.val = 0 := by
  apply (TensorProduct.piLeft k A (fun _ : Fin n => K)).injective
  rw [map_zero]
  exact funext fun i => (test_tensor k v _ i).trans
    (sub_eq_zero.mpr (((mem_centralizer k K A _).mp x.property) (v i)).eq)

end CatLib.ModuleObjects
