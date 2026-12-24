/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:39:09 +08:00
-/
module

public import CatLib.LinearAlgebra.IrreducibleCoefficients

/-! # Reduction of a trilinear test to irreducible coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace
open Matrix
open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [FiniteDimensional ℂ A] {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)
  {I : Type*} [Fintype I] (a : I → A)

include ht in
theorem matrix_test (w : I → ℂ) (h : ∀ n (ρ : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ),
    MatrixIrreducible ρ → ∀ v, 0 ≤ ∑ i, (star v ⬝ᵥ ρ (a i) *ᵥ v) * w i) (x : A) :
    0 ≤ ∑ i, t (star x * x * a i) * w i := by
  obtain ⟨S,f,d,π,v,b,irr,pos,eq⟩ := ht.density_decomposition x
  simp_rw [eq,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [← Finset.mul_sum]
  exact _root_.mul_nonneg (Complex.zero_le_real.mpr (pos j).le) (h _ _ (irr j) (v j))

/-- The triple inequality in orthonormal matrix coordinates.
The factor `w i` is the reciprocal dimension in the Schur criterion. -/
def IrreducibleTriples (w : I → ℂ) : Prop :=
  ∀ n m k (π : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (σ : A →⋆ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (ρ : A →⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ),
    MatrixIrreducible π → MatrixIrreducible σ → MatrixIrreducible ρ →
    ∀ u v r, 0 ≤ ∑ i, (star u ⬝ᵥ π (a i) *ᵥ u) * (star v ⬝ᵥ σ (a i) *ᵥ v) *
      (star r ⬝ᵥ ρ (a i) *ᵥ r) * w i

include ht in
theorem irreducibleTriples_iff (w : I → ℂ) :
    IrreducibleTriples a w ↔ ∀ x y z : A, 0 ≤ ∑ i,
      t (star x * x * a i) * t (star y * y * a i) * t (star z * z * a i) * w i := by
  constructor
  · intro h x y z
    let D (b : A) (i : I) := t (star b * b * a i)
    simp only [mul_assoc (G := ℂ)]
    refine ht.matrix_test a (fun i => D y i * (D z i * w i)) ?_ x
    intro n π hπ u
    let p (i) := star u ⬝ᵥ π (a i) *ᵥ u
    conv => rhs; arg 2; ext i; rw [mul_left_comm]
    refine ht.matrix_test a (fun i => p i * (D z i * w i)) ?_ y
    intro m σ hσ v
    let q (i) := star v ⬝ᵥ σ (a i) *ᵥ v
    conv => rhs; arg 2; ext i; rw [mul_left_comm (p i),mul_left_comm]
    refine ht.matrix_test a (fun i => q i * (p i * w i)) ?_ z
    intro k ρ hρ r
    simpa only [q,p,mul_assoc] using h _ _ _ ρ σ π hρ hσ hπ r v u
  · intro h n m k π σ ρ _ _ _ u v r
    obtain ⟨x,hx⟩ := ht.matrixState_density π u
    obtain ⟨y,hy⟩ := ht.matrixState_density σ v
    obtain ⟨z,hz⟩ := ht.matrixState_density ρ r
    simpa only [hx,hy,hz] using h x y z

end CatLib.IsPositiveTrace
