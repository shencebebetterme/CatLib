/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:42:42 +08:00
-/
module

public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Connected surface correlators of a commutative Frobenius algebra -/

@[expose] public section
namespace CatLib.ModularFunctor
open Coalgebra LinearMap TensorProduct
open scoped TensorProduct RingTheory.LinearMap
variable (k : Type*) [CommSemiring k] {A : Type*} [CommSemiring A] [Algebra k A]
  [Coalgebra k A] [Coalgebra.IsFrobenius k A]

/-- The handle element of a commutative Frobenius algebra is the product
of the two output circles of the coproduct of the unit. -/
def frobeniusHandle : A := μ[k] (comul (R := k) (1 : A))

/-- A connected genus-`g` correlator, with the product of its boundary
inputs collected in `a`. -/
def surfaceCorrelator (g : ℕ) (a : A) : k :=
  counit (R := k) (frobeniusHandle k ^ g * a)

variable {S : Finset (A × A)}
  (dualPairs : comul (R := k) (1 : A) = ∑ p ∈ S, p.1 ⊗ₜ[k] p.2)
include dualPairs

/-- The two legs of the copairing are dual for the Frobenius pairing. -/
theorem frobeniusPairing_resolution (a : A) :
    ∑ p ∈ S, counit (R := k) (a * p.1) • p.2 = a := by
  simpa [dualPairs, tmul_sum, IsFrobenius.right_def] using
    congr(TensorProduct.lid k A ((counit (R := k)).rTensor A
      ($IsFrobenius.right_eq_comul_comp_mul' (a ⊗ₜ[k] 1))))

/-- Contracting one boundary on each of two connected components gives the
genus sum and multiplies their remaining inputs. -/
theorem surfaceCorrelator_separating (g h : ℕ) (a b : A) :
    ∑ p ∈ S, surfaceCorrelator k g (a * p.1) * surfaceCorrelator k h (p.2 * b) =
      surfaceCorrelator k (g+h) (a*b) := by
  let f : A →ₗ[k] k := counit ∘ₗ LinearMap.mulRight k (frobeniusHandle k ^ h * b)
  have eqn := congrArg f (frobeniusPairing_resolution k dualPairs (frobeniusHandle k ^ g * a))
  simpa [f, surfaceCorrelator, pow_add, mul_assoc, mul_left_comm, mul_comm] using eqn

omit [Coalgebra.IsFrobenius k A] in
/-- Contracting two boundaries on the same component inserts one handle. -/
theorem surfaceCorrelator_nonseparating (g : ℕ) (a : A) :
    ∑ p ∈ S, surfaceCorrelator k g (a * p.1 * p.2) = surfaceCorrelator k (g+1) a := by
  have handle : frobeniusHandle k = ∑ p ∈ S, p.1 * p.2 := by
    simp [frobeniusHandle, dualPairs]
  simp only [surfaceCorrelator, ← map_sum]
  congr 1
  rw [pow_succ, mul_right_comm _ _ a, handle, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ac_rfl

end CatLib.ModularFunctor
