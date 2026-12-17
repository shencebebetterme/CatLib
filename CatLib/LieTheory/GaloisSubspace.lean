/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:45:53 +08:00
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Dimension.Free

/-! # A rational vector in a Galois-stable subspace

In a nonzero stable subspace, take a vector with minimal support in an
extended basis. Normalize a nonzero coordinate. Subtracting any conjugate
reduces the support, so every coordinate is fixed and lies in the base field.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisSubspace
open Module
open scoped TensorProduct

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]

/-- Apply a field automorphism on the coefficient factor. -/
def conjugate (σ : K ≃ₐ[k] K) : K ⊗[k] V ≃ₗ[k] K ⊗[k] V :=
  TensorProduct.congr σ.toLinearEquiv (LinearEquiv.refl k V)

@[simp] theorem conjugate_tmul (σ : K ≃ₐ[k] K) (a : K) (v : V) :
    conjugate σ (a ⊗ₜ[k] v) = σ a ⊗ₜ[k] v := rfl

@[simp] theorem conjugate_symm_apply (σ : K ≃ₐ[k] K) (x : K ⊗[k] V) :
    conjugate σ.symm (conjugate σ x) = x :=
  (conjugate σ).symm_apply_apply x

@[simp] theorem conjugate_apply_symm (σ : K ≃ₐ[k] K) (x : K ⊗[k] V) :
    conjugate σ (conjugate σ.symm x) = x :=
  (conjugate σ).apply_symm_apply x

@[simp] theorem conjugate_smul (σ : K ≃ₐ[k] K) (a : K) (x : K ⊗[k] V) :
    conjugate σ (a • x) = σ a • conjugate σ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul b v => simp [TensorProduct.smul_tmul',smul_eq_mul]

theorem repr_conjugate {ι : Type*} (b : Basis ι k V) (σ : K ≃ₐ[k] K) (x : K ⊗[k] V) (i : ι) :
    (b.baseChange K).repr (conjugate σ x) i = σ ((b.baseChange K).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul a v => simp [Algebra.smul_def]

variable [FiniteDimensional k V] [IsGalois k K]

/-- A nonzero Galois-stable subspace contains a nonzero rational vector. -/
theorem exists_nonzero_tmul (U : Submodule K (K ⊗[k] V)) (nz : U ≠ ⊥)
    (stable : ∀ σ : K ≃ₐ[k] K, ∀ x ∈ U, conjugate σ x ∈ U) :
    ∃ v : V, v ≠ 0 ∧ (1 : K) ⊗ₜ[k] v ∈ U := by
  classical
  let b := finBasis k V
  let B := b.baseChange K
  let supp (x : K ⊗[k] V) := (B.repr x).support
  obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have ex : ∃ n : ℕ, ∃ x ∈ U, x ≠ 0 ∧ (supp x).card = n := ⟨_,y,hy,ny,rfl⟩
  obtain ⟨x,hx,nx,mx⟩ := Nat.find_spec ex
  obtain ⟨i,hi⟩ : ∃ i, B.repr x i ≠ 0 := by
    by_contra! h
    exact nx (B.repr.injective (by ext j; simp [h]))
  let z := (B.repr x i)⁻¹ • x
  have hz : z ∈ U := U.smul_mem _ hx
  have zi : B.repr z i = 1 := by simp [z,hi]
  have fixed (σ : K ≃ₐ[k] K) : conjugate σ z = z := by
    by_contra ne
    let w := conjugate σ z - z
    have nw : w ≠ 0 := sub_ne_zero.mpr ne
    have lt : supp w ⊂ supp x := by
      constructor
      · intro j hj
        by_contra nj
        have ej : B.repr x j = 0 := by simpa [supp] using nj
        have zz : B.repr z j = 0 := by simp [z,ej]
        apply (Finsupp.mem_support_iff.mp hj)
        simp [w,B,repr_conjugate,show (b.baseChange K).repr z j = 0 from zz]
      · intro h
        have hiw := h (Finsupp.mem_support_iff.mpr hi)
        apply (Finsupp.mem_support_iff.mp hiw)
        simp [w,B,repr_conjugate,show (b.baseChange K).repr z i = 1 from zi]
    exact (Nat.not_le_of_lt (Finset.card_lt_card lt))
      (mx.le.trans (Nat.find_min' ex ⟨w,U.sub_mem (stable σ z hz) hz,nw,rfl⟩))
  have rat (j) : B.repr z j ∈ Set.range (algebraMap k K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    rw [← repr_conjugate, fixed]
  choose a ha using rat
  let v := ∑ j, a j • b j
  have eq : (1 : K) ⊗ₜ[k] v = z := by
    unfold v
    rw [TensorProduct.tmul_sum]
    conv_rhs => rw [← B.sum_repr z]
    apply Finset.sum_congr rfl
    intro j _
    rw [← ha,Algebra.algebraMap_eq_smul_one]
    simp [B]
  refine ⟨v, fun hv => ?_,eq.symm ▸ hz⟩
  have zz : z = 0 := by simp [← eq,hv]
  simp [zz] at zi

end CatLib.GaloisSubspace
