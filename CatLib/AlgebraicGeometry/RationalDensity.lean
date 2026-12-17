/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:02:42 +08:00
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic

/-! # Algebraic points of nonempty opens

Let an affine variety be defined over an algebraically closed subfield.
A principal open, even one defined using arbitrary extension coefficients,
contains a point over that subfield as soon as it contains a point over
the extension. Expand its defining polynomial in a basis for the finite span
of its coefficients and apply the Nullstellensatz to one component.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine
open MvPolynomial

variable {σ K k : Type*} [Field K] [Field k] [Algebra K k]

/-- Split the coefficients of a polynomial into finitely many independent
directions over the ground field. -/
theorem exists_independent_expansion (K : Type*) [Field K] [Algebra K k]
    (p : MvPolynomial σ k) :
    ∃ (n : ℕ) (b : Fin n → k) (q : Fin n → MvPolynomial σ K), LinearIndependent K b ∧
      ∀ x : σ → k, eval x p = ∑ i, b i * aeval x (q i) := by
  classical
  let V := Submodule.span K (p.coeff '' (p.support : Set (σ →₀ ℕ)))
  have : FiniteDimensional K V := FiniteDimensional.span_of_finite K
    (p.support.finite_toSet.image _)
  let v (d : σ →₀ ℕ) : V := ⟨p.coeff d, by
    by_cases hd : d ∈ p.support
    · exact Submodule.subset_span (Set.mem_image_of_mem _ hd)
    · rw [notMem_support_iff.mp hd]
      exact V.zero_mem⟩
  let b := Module.finBasis K V
  let q (i : Fin (Module.finrank K V)) :=
    ∑ d ∈ p.support, monomial d (b.repr (v d) i)
  refine ⟨_, V.subtype ∘ b, q, b.linearIndependent.map' V.subtype V.ker_subtype, fun x => ?_⟩
  conv_lhs => rw [p.as_sum]
  simp only [q, map_sum, eval_monomial, aeval_monomial, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp only [← mul_assoc, ← Finset.sum_mul]
  have h := congrArg V.subtype (b.sum_repr (v d))
  simp only [map_sum, map_smul, Algebra.smul_def] at h
  simp only [Function.comp_apply, mul_comm (V.subtype (b _))]
  rw [h]
  rfl

/-- A principal open over the extension contains a rational point over
the algebraically closed ground field satisfying **all** ground-field
equations that hold at the original point. -/
theorem exists_rational_point [Finite σ] (K : Type*) [Field K] [IsAlgClosed K] [Algebra K k]
    (x : σ → k) (p : MvPolynomial σ k) (hp : eval x p ≠ 0) :
    ∃ y : σ → K, eval (algebraMap K k ∘ y) p ≠ 0 ∧
      ∀ f : MvPolynomial σ K, aeval x f = 0 → aeval y f = 0 := by
  obtain ⟨n,b,q,hb,e⟩ := exists_independent_expansion K p
  let I := RingHom.ker (aeval (R := K) x)
  obtain ⟨i, hi⟩ : ∃ i, aeval x (q i) ≠ 0 := by
    by_contra! h
    exact hp (by simp [e, h])
  have : I.IsPrime := RingHom.ker_isPrime _
  have hn : q i ∉ vanishingIdeal K (zeroLocus K I) := by
    rw [IsPrime.vanishingIdeal_zeroLocus]
    exact hi
  rw [mem_vanishingIdeal_iff] at hn
  push Not at hn
  obtain ⟨y, hy, ne⟩ := hn
  refine ⟨y, fun h => ne ?_, fun f hf => hy f hf⟩
  apply Fintype.linearIndependent_iff.mp hb (fun j => aeval (R := K) y (q j)) _ i
  rw [e] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
  rw [Algebra.smul_def, mul_comm]
  congr 1
  change (IsScalarTower.toAlgHom K K k) (aeval y (q j)) = _
  rw [comp_aeval_apply]
  rfl

/-- The algebraic point has all its coordinates in a single number field
inside the original field. The equations may have algebraic coefficients. -/
theorem exists_numberField_point [Finite σ] [IsAlgClosed k] [CharZero k]
    (x : σ → k) (p : MvPolynomial σ k) (hp : eval x p ≠ 0) :
    ∃ K : IntermediateField ℚ k, NumberField K ∧ ∃ y : σ → K,
      eval (fun i => (y i : k)) p ≠ 0 ∧
      ∀ f : MvPolynomial σ (algebraicClosure ℚ k), aeval x f = 0 →
        aeval (fun i => (y i : k)) f = 0 := by
  let L := algebraicClosure ℚ k
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨z,hz,h⟩ := exists_rational_point L x p hp
  let S := Set.range (fun i => (z i : k))
  let K := IntermediateField.adjoin ℚ S
  have : Finite S := Set.finite_range _
  have fd : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (z i).property)
  let y : σ → K := fun i => ⟨z i, IntermediateField.subset_adjoin ℚ S (Set.mem_range_self i)⟩
  refine ⟨K, { to_finiteDimensional := fd }, y, hz, fun f hf => ?_⟩
  have e := congrArg (IsScalarTower.toAlgHom L L k) (h f hf)
  rw [comp_aeval_apply, map_zero] at e
  exact e

end CatLib.Affine
