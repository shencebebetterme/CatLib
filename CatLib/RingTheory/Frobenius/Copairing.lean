/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:38:09 +08:00
-/
module

public import CatLib.RingTheory.Frobenius.Separable
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Dual sums for a Frobenius functional

A perfect multiplication pairing on a finite projective algebra admits
a finite expression for the inverse copairing, even if the module is not
free. Expanding one tensor factor and contracting the other gives the
centrality identity directly.

See Schommer-Pries, *The classification of two-dimensional extended
topological field theories*, pp. 260–264. The formulation follows
quantum-topology 4934c65, R0285, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
open scoped TensorProduct
namespace Frobenius
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The two resolutions of the identity for a perfect multiplication pairing. -/
theorem exists_dual_sums [Module.Finite R A] [Module.Projective R A] (ε : A →ₗ[R] R)
    (h : Function.Bijective ((LinearMap.mul R A).compr₂ ε)) :
    ∃ (n : ℕ) (p q : Fin n → A), (∀ a, ∑ i, ε (a * p i) • q i = a) ∧
      ∀ a, ∑ i, ε (q i * a) • p i = a := by
  obtain ⟨t, ht⟩ := (dualTensorHom_bijective (R := R) (M := A) (N := A)).2 LinearMap.id
  obtain ⟨s, rfl⟩ := LinearMap.rTensor_surjective A h.2 t
  obtain ⟨n,q,p,rfl⟩ := TensorProduct.exists_sum_tmul_eq s
  have g (a : A) : ∑ i, ε (q i * a) • p i = a := by
    simpa using LinearMap.congr_fun ht a
  refine ⟨n,p,q,fun a => h.1 ?_,g⟩
  ext z
  change ε ((∑ i, ε (a * p i) • q i) * z) = ε (a * z)
  conv => rhs; rw [← g z]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {ι : Type*} [Fintype ι]

/-- A contraction identity with arbitrary external factors. -/
theorem sum_tmul_eq_of_dual_sums {κ : Type*} [Fintype κ] (ε : A →ₗ[R] R) (p q : ι → A)
    (u t : κ → A) (v : ι → A)
    (g : ∀ a, ∑ i, ε (q i * a) • p i = a)
    (h : ∀ j, ∑ i, ε (q j * u i) • t i = v j) :
    ∑ i, u i ⊗ₜ[R] t i = ∑ i, p i ⊗ₜ[R] v i := by
  conv => lhs; arg 2; ext i; rw [← g (u i)]
  simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul]
  rw [Finset.sum_comm]
  simp only [← TensorProduct.tmul_sum, h]

/-- The inverse copairing is central even without symmetry of the functional. -/
theorem central_sum_of_dual_sums (ε : A →ₗ[R] R) (p q : ι → A)
    (h : ∀ a, ∑ i, ε (a * p i) • q i = a) (g : ∀ a, ∑ i, ε (q i * a) • p i = a) :
    IsCentralElement (∑ i, p i ⊗ₜ[R] q i) := by
  intro w
  simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  apply sum_tmul_eq_of_dual_sums ε p q (fun i => w * p i) q (fun i => q i * w) g
  intro j
  simpa only [mul_assoc] using h (q j * w)

end Frobenius
