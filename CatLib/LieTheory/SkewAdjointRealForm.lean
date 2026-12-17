/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:52:38 +08:00
-/
module

public import CatLib.LieTheory.ScalarExtension
public import Mathlib.Algebra.Lie.OfAssociative

/-! # The skew-adjoint Lie algebra as a real form of a complex star algebra

Kirillov, Example 3.50. -/

@[expose] public section

namespace CatLib.LieTheory

open TensorProduct Complex
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Skew-adjoint elements are closed under the commutator bracket over the reals. -/
def skewAdjointLie : LieSubalgebra ℝ A where
  toSubmodule := skewAdjoint.submodule ℝ A
  lie_mem' := by
    intro x y hx hy
    change star x = -x at hx
    change star y = -y at hy
    change star (x * y - y * x) = -(x * y - y * x)
    simp [hx, hy]

/-- Real and imaginary parts on the complex factor give a two-term tensor decomposition. -/
theorem complexTensor_decompose {V : Type*} [AddCommGroup V] [Module ℝ V] (t : ℂ ⊗[ℝ] V) :
    ∃ u v : V, t = 1 ⊗ₜ[ℝ] u + I ⊗ₜ[ℝ] v := by
  induction t using TensorProduct.inductionOn with
  | tmul z x =>
    refine ⟨z.re • x, z.im • x, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    congr 1
    simp [Complex.real_smul, Complex.re_add_im]
  | add x y hx hy =>
    obtain ⟨u, v, rfl⟩ := hx
    obtain ⟨a, b, rfl⟩ := hy
    exact ⟨u + a, v + b, by simp [TensorProduct.tmul_add]; abel⟩

/-- Complexifying the skew-adjoint Lie algebra recovers the full commutator Lie algebra. -/
noncomputable def complexifySkewAdjointEquiv : (ℂ ⊗[ℝ] skewAdjointLie (A := A)) ≃ₗ⁅ℂ⁆ A := by
  let f := liftLieBaseChange (A := ℂ) (skewAdjointLie (A := A)).incl
  apply LieEquiv.ofBijective f
  have calcF (u v : skewAdjointLie (A := A)) :
      f (1 ⊗ₜ[ℝ] u + I ⊗ₜ[ℝ] v) = (u : A) + I • (v : A) := by
    rw [map_add]
    change (1 : ℂ) • (u : A) + I • (v : A) = _
    rw [one_smul]
  constructor
  · intro x y h
    obtain ⟨u, v, rfl⟩ := complexTensor_decompose x
    obtain ⟨a, b, rfl⟩ := complexTensor_decompose y
    rw [calcF, calcF] at h
    have hh := (bijective_skewAdjoint_decomposition (A := A)).1 (a₁ := (u, v)) (a₂ := (a, b)) h
    cases Prod.ext_iff.mp hh with
    | intro hu hv => cases hu; cases hv; rfl
  · intro z
    obtain ⟨⟨u, v⟩, hz⟩ := (bijective_skewAdjoint_decomposition (A := A)).2 z
    exact ⟨1 ⊗ₜ[ℝ] u + I ⊗ₜ[ℝ] v, (calcF u v).trans hz⟩

end CatLib.LieTheory
