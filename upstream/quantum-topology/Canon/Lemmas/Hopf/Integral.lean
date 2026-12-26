/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Basic properties of integrals in and on bialgebras and Hopf algebras.
-/
public import Canon.Hopf.Integral
public import Canon.Lemmas.Hopf.Adjoint
public import Canon.Lemmas.Hopf.Antipode
public import Canon.Lemmas.Hopf.AntipodeInvolutive
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
/-! # Lemmas on integrals -/

open Coalgebra HopfAlgebra WithConv TensorProduct

namespace Hopf

section Bialgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- `(id ⊗ φ) (Δ x)` in Sweedler form: if `Δ x = ∑ lᵢ ⊗ rᵢ` it is `∑ φ(rᵢ) lᵢ`. -/
theorem rid_lTensor_comul_eq_sum {ι : Type*} (φ : A →ₗ[R] R) {x : A} (s : Finset ι)
    (l r : ι → A) (h : ∑ i ∈ s, l i ⊗ₜ[R] r i = comul x) :
    TensorProduct.rid R A (φ.lTensor A (comul x)) = ∑ i ∈ s, φ (r i) • l i := by
  rw [← h]
  simp

/-- `(φ ⊗ id) (Δ x)` in Sweedler form: if `Δ x = ∑ lᵢ ⊗ rᵢ` it is `∑ φ(lᵢ) rᵢ`. -/
theorem lid_rTensor_comul_eq_sum {ι : Type*} (φ : A →ₗ[R] R) {x : A} (s : Finset ι)
    (l r : ι → A) (h : ∑ i ∈ s, l i ⊗ₜ[R] r i = comul x) :
    TensorProduct.lid R A (φ.rTensor A (comul x)) = ∑ i ∈ s, φ (l i) • r i := by
  rw [← h]
  simp

/-- A left integral on `A` in Sweedler form: if `Δ x = ∑ lᵢ ⊗ rᵢ` then `∑ φ(rᵢ) lᵢ = φ(x) 1`. -/
theorem IsLeftIntegralOn.sum_comul {ι : Type*} {φ : A →ₗ[R] R} (hφ : IsLeftIntegralOn R φ)
    {x : A} (s : Finset ι) (l r : ι → A) (h : ∑ i ∈ s, l i ⊗ₜ[R] r i = comul x) :
    ∑ i ∈ s, φ (r i) • l i = φ x • (1 : A) := by
  rw [← rid_lTensor_comul_eq_sum φ s l r h, hφ x]

/-- A right integral on `A` in Sweedler form: if `Δ x = ∑ lᵢ ⊗ rᵢ` then
`∑ φ(lᵢ) rᵢ = φ(x) 1`. -/
theorem IsRightIntegralOn.sum_comul {ι : Type*} {φ : A →ₗ[R] R} (hφ : IsRightIntegralOn R φ)
    {x : A} (s : Finset ι) (l r : ι → A) (h : ∑ i ∈ s, l i ⊗ₜ[R] r i = comul x) :
    ∑ i ∈ s, φ (l i) • r i = φ x • (1 : A) := by
  rw [← lid_rTensor_comul_eq_sum φ s l r h, hφ x]

/-- A left integral on `A` is a left integral in the convolution algebra of linear forms:
`ψ * φ = ψ 1 • φ`. -/
theorem IsLeftIntegralOn.convMul {φ : A →ₗ[R] R} (h : IsLeftIntegralOn R φ) (ψ : A →ₗ[R] R) :
    toConv ψ * toConv φ = ψ 1 • toConv φ := by
  ext x
  rw [(ℛ R x).convMul_apply]
  have := congrArg ψ (h.sum_comul _ _ _ (ℛ R x).eq)
  simp only [map_sum, map_smul, smul_eq_mul] at this
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  simpa [mul_comm] using this

/-- A right integral on `A` is a right integral in the convolution algebra of linear forms:
`φ * ψ = ψ 1 • φ`. -/
theorem IsRightIntegralOn.convMul {φ : A →ₗ[R] R} (h : IsRightIntegralOn R φ) (ψ : A →ₗ[R] R) :
    toConv φ * toConv ψ = ψ 1 • toConv φ := by
  ext x
  rw [(ℛ R x).convMul_apply]
  have := congrArg ψ (h.sum_comul _ _ _ (ℛ R x).eq)
  simp only [map_sum, map_smul, smul_eq_mul] at this
  simpa [mul_comm] using this

/-- On a bialgebra that is projective as a module, the left integrals on `A` are exactly the
left integrals in the convolution algebra of linear forms (the dual algebra), whose counit is
evaluation at `1`. -/
theorem isLeftIntegralOn_iff_convMul [Module.Projective R A] (φ : A →ₗ[R] R) :
    IsLeftIntegralOn R φ ↔ ∀ ψ : A →ₗ[R] R, toConv ψ * toConv φ = ψ 1 • toConv φ := by
  refine ⟨fun h ψ => h.convMul ψ, fun h x => ?_⟩
  apply Module.eval_apply_injective R
  ext ψ
  have := congrArg (fun f => f x) (h ψ)
  rw [(ℛ R x).convMul_apply] at this
  rw [rid_lTensor_comul_eq_sum φ _ _ _ (ℛ R x).eq]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.Dual.eval_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  simpa [mul_comm] using this

end Bialgebra

section HopfAlgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- A surjective antipode sends left integrals to right integrals. -/
theorem IsLeftIntegral.antipode {Λ : A} (h : IsLeftIntegral R Λ)
    (hS : Function.Surjective (antipode R (A := A))) :
    IsRightIntegral R (antipode R Λ) := fun x => by
  obtain ⟨y, rfl⟩ := hS x
  rw [← antipode_mul_antidistrib, h y, map_smul, counit_antipode]

/-- A surjective antipode sends right integrals to left integrals. -/
theorem IsRightIntegral.antipode {Λ : A} (h : IsRightIntegral R Λ)
    (hS : Function.Surjective (antipode R (A := A))) :
    IsLeftIntegral R (antipode R Λ) := fun x => by
  obtain ⟨y, rfl⟩ := hS x
  rw [← antipode_mul_antidistrib, h y, map_smul, counit_antipode]

/-- The antipode of an involutory Hopf algebra is bijective. -/
theorem IsInvolutory.bijective (h : IsInvolutory R A) :
    Function.Bijective (antipode R (A := A)) :=
  Function.Involutive.bijective h

end HopfAlgebra

section AdInvariant

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

variable (k A) in
/-- Right multiplication by the antipode, `a ↦ (z ↦ z * S a)`, as an algebra homomorphism into
the endomorphisms of `A`. -/
noncomputable def mulRightAntipode : A →ₐ[k] Module.End k A :=
  AlgHom.ofLinearMap ((LinearMap.mul k A).flip ∘ₗ antipode k)
    (by ext z; simp)
    (fun a b => by ext z; simp [antipode_mul_antidistrib, mul_assoc])

@[simp]
theorem mulRightAntipode_apply (a z : A) : mulRightAntipode k A a z = z * antipode k a := by
  simp [mulRightAntipode]

end AdInvariant

end Hopf
