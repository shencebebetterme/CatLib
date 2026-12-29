/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:05:50 +08:00
-/
module

public import CatLib.NumberTheory.PrimitiveAutomorphism

/-! # Common powers under scalar conjugation

One automorphism acts by the same exponent on all roots of unity of
any prescribed order. All coprime exponents occur.
-/

@[expose] public section
namespace CatLib

/-- Any complex involution is rational and is fixed by every field automorphism. -/
theorem map_sq_one (σ : ℂ ≃+* ℂ) {x : ℂ} (h : x ^ 2 = 1) : σ x = x := by
  rcases sq_eq_one_iff.mp h with rfl | rfl <;> simp

namespace CyclotomicProjection

/-- A common reduced exponent, including for nonprimitive roots. -/
theorem automorphism_power (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) :
    ∃ j : Fin N, N.Coprime j.val ∧ ∀ x : ℂ, x ^ N = 1 → σ x = x ^ j.val := by
  have hz := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  obtain ⟨j,hj,c,e⟩ := hz.isPrimitiveRoot_iff.mp (hz.map_of_injective σ.injective)
  refine ⟨⟨j,hj⟩,c.symm,fun x hx => ?_⟩
  obtain ⟨k,_,rfl⟩ := hz.eq_pow_of_pow_eq_one hx
  rw [map_pow,← e,← pow_mul,← pow_mul,Nat.mul_comm]

/-- An exact finite test for conjugacy of a tuple of roots. -/
theorem exists_automorphism_iff {I : Type*} {N : ℕ} [NeZero N]
    {x y : I → ℂ} (hx : ∀ i, x i ^ N = 1) :
    (∃ σ : ℂ ≃+* ℂ, ∀ i, σ (x i) = y i) ↔
      ∃ j : Fin N, N.Coprime j.val ∧ ∀ i, x i ^ j.val = y i := by
  constructor
  · rintro ⟨σ,e⟩
    obtain ⟨j,c,p⟩ := automorphism_power N σ
    exact ⟨j,c,fun i => (p _ (hx i)).symm.trans (e i)⟩
  · rintro ⟨j,c,p⟩
    obtain ⟨σ,e⟩ := power_automorphism (NeZero.pos _) c
    exact ⟨σ.toRingEquiv,fun i => (e _ (hx i)).trans (p i)⟩

end CyclotomicProjection
end CatLib
