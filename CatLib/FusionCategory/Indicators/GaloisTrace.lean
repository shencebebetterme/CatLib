/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:19:43 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.HigherRotationIndicator
public import CatLib.LinearAlgebra.FiniteOrderSpectrum
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! # Galois action on traces of finite-order rotations

The power automorphism of a cyclotomic field acts on such a trace by raising
the rotation to the same power. This gives the trace calculation in (5.6)–(5.7)
of Dong–Lin–Ng.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Polynomial Module Module.End
open scoped Classical

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

/-- In residue characteristic `q`, a trace of period `q` reduces to the
dimension, since every eigenvalue reduces to one. -/
theorem prime_order_trace_reduction {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {q : ℕ} (hq : q.Prime) (T : Module.End F V) (period : T^q=1)
    {K : Type*} [CommRing K] [IsDomain K] [CharP K q] (f : integralClosure ℤ F →+* K) :
    ∃ x : integralClosure ℤ F, (x : F) = LinearMap.trace F V T ∧ f x = finrank F V := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨z, root, tr⟩ := finite_order_trace_spectrum T period
  let a (i) : integralClosure ℤ F := ⟨z i, IsIntegral.of_pow hq.pos (by rw [root]; exact isIntegral_one)⟩
  have red (i) : f (a i) = 1 := by
    apply frobenius_inj K q
    have h : a i ^ q = 1 := Subtype.ext (root i)
    rw [map_one, frobenius_def, ← map_pow, h, map_one]
  refine ⟨∑ i, a i, ?_, by simp [red]⟩
  simpa [a] using (tr 1).symm

/-- A Galois power on roots of unity acts by that power on each eigenvalue,
with its full multiplicity. The zero-dimensional space is included. -/
theorem galois_finite_order_trace_pow {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {N : ℕ} [NeZero N] (T : Module.End F V) (period : T^N=1)
    {ζ : F} (prim : IsPrimitiveRoot ζ N) (σ : F ≃ₐ[ℚ] F) (a k : ℕ)
    (power : σ ζ=ζ^a) : σ (LinearMap.trace F V (T^k))=LinearMap.trace F V (T^(k*a)) := by
  obtain ⟨z, root, trace⟩ := finite_order_trace_spectrum T period
  have value (j) : σ (z j) = z j ^ a := by
    obtain ⟨l,_,eq⟩ := prim.eq_pow_of_pow_eq_one (root j)
    rw [←eq,map_pow,power,←pow_mul,←pow_mul,Nat.mul_comm]
  rw [trace,trace,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_pow,value,←pow_mul,Nat.mul_comm]

end CatLib
