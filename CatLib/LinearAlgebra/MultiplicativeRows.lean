/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:43:07 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! # Exhaustion of multiplicative rows of a structure table

A complete set of distinct normalized rows satisfying the same product
relations forms an invertible matrix and exhausts every such row. This
works directly with structure constants over the residue field, without
lifting the characters or requiring integral models of a common ring.
-/

@[expose] public section
namespace CatLib
open Matrix Finset
variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

/-- The scalar coordinates of a character on the given structure table. -/
def IsMultiplicativeRow (M : ι → ι → ι → F) (x : ι → F) : Prop :=
  ∀ j k, x j * x k = ∑ l, M j k l * x l

namespace IsMultiplicativeRow
variable {M : ι → ι → ι → F} {A B : Matrix ι ι F} {u : ι}

omit [DecidableEq ι] in
private theorem evaluate {x : ι → F} (h : IsMultiplicativeRow M x)
    (v : ι → F) (j : ι) (a : F) :
    x ⬝ᵥ (fun l => (∑ m, M j m l * v m) - a * v l) = (x j - a) * (x ⬝ᵥ v) := by
  simp only [dotProduct,mul_sub,sum_sub_distrib,sub_mul,Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_assoc,h j k,Finset.sum_mul]
    exact sum_congr rfl fun l _ => by ring
  · exact sum_congr rfl fun l _ => mul_left_comm _ _ _

/-- Products of separating linear functions isolate a row from any finite
collection of other rows. -/
theorem separate {x : ι → F} (hx : IsMultiplicativeRow M x)
    (xu : x u = 1) (ha : ∀ i, IsMultiplicativeRow M (A i))
    (s : Finset ι) (different : ∀ k ∈ s, x ≠ A k) :
    ∃ v : ι → F, x ⬝ᵥ v ≠ 0 ∧ ∀ k ∈ s, A k ⬝ᵥ v = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Pi.single u 1,by rw [dotProduct_single,xu,one_mul];exact one_ne_zero,by simp⟩
  | @insert k s _ ih =>
    obtain ⟨v,nz,zero⟩ := ih fun i hi => different i (mem_insert_of_mem hi)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (different k (mem_insert_self _ _))
    refine ⟨fun l => (∑ m, M j m l * v m) - A k j * v l,?_,?_⟩
    · rw [hx.evaluate]
      exact mul_ne_zero (sub_ne_zero.mpr hj) nz
    · intro i hi
      rw [(ha i).evaluate]
      rcases mem_insert.mp hi with rfl|hi
      · rw [sub_self,zero_mul]
      · rw [zero i hi,mul_zero]

/-- Distinct normalized multiplicative rows give an invertible square
matrix over the field of values. -/
theorem det_ne_zero (ha : ∀ i, IsMultiplicativeRow M (A i))
    (one : ∀ i, A i u = 1) (inj : Function.Injective A) : A.det ≠ 0 := by
  choose v nz zero using fun i => (ha i).separate (one i) ha (univ.erase i)
    (fun k hk => inj.ne (mem_erase.mp hk).1.symm)
  let C := Matrix.of fun j i => v i j * (A i ⬝ᵥ v i)⁻¹
  apply Matrix.det_ne_zero_of_right_inverse (B := C)
  ext i j
  rw [Matrix.mul_apply',Matrix.one_apply]
  have eq : (A i ⬝ᵥ fun k => C k j) = (A i ⬝ᵥ v j) * (A j ⬝ᵥ v j)⁻¹ := by
    simp only [C,Matrix.of_apply,dotProduct,Finset.sum_mul,mul_assoc]
  rw [eq]
  split
  · subst j
    exact mul_inv_cancel₀ (nz i)
  · rename_i h
    rw [zero j i (mem_erase.mpr ⟨h,mem_univ _⟩),zero_mul]

/-- Any further normalized character coincides with a row. -/
theorem exists_row {x : ι → F} (hx : IsMultiplicativeRow M x) (xu : x u = 1)
    (ha : ∀ i, IsMultiplicativeRow M (A i)) (det : A.det ≠ 0) : ∃ k, x = A k := by
  by_contra! missing
  obtain ⟨v,nz,zero⟩ := hx.separate xu ha univ (fun k _ => missing k)
  have eq : A *ᵥ v = A *ᵥ 0 := by rw [mulVec_zero];exact funext fun i => zero i (mem_univ i)
  have vt := Matrix.mulVec_injective_iff_isUnit.mpr
    (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr det)) eq
  exact nz (by rw [vt,dotProduct_zero])

/-- Two full character tables for the same multiplication constants
agree up to a permutation of rows. -/
theorem matching (ha : ∀ i, IsMultiplicativeRow M (A i)) (det : A.det ≠ 0)
    (hb : ∀ i, IsMultiplicativeRow M (B i)) (one : ∀ i, B i u = 1)
    (inj : Function.Injective B) : ∃ π : Equiv.Perm ι, ∀ i, A (π i) = B i := by
  choose f hf using fun i => (hb i).exists_row (one i) ha det
  have mono : Function.Injective f := fun i j e => inj ((hf i).trans (e ▸ (hf j).symm))
  exact ⟨Equiv.ofBijective f ⟨mono,Finite.surjective_of_injective mono⟩,fun i => (hf i).symm⟩

end IsMultiplicativeRow
end CatLib
