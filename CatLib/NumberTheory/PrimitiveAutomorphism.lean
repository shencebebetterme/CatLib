/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:47:13 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicProjection

/-! # Changing a primitive root by an automorphism of the complex numbers
-/

@[expose] public section
noncomputable section
namespace IsPrimitiveRoot
/-- Any two primitive roots of the same order are Galois conjugate. -/
theorem exists_aut {n : ℕ} [NeZero n] {x y : ℂ} (hx : IsPrimitiveRoot x n)
    (hy : IsPrimitiveRoot y n) : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ x = y := by
  obtain ⟨j,_,hj,h⟩ := hx.isPrimitiveRoot_iff.mp hy
  obtain ⟨σ,hσ⟩ := CatLib.CyclotomicProjection.power_automorphism (NeZero.pos n) hj.symm
  exact ⟨σ,(hσ x hx.pow_eq_one).trans h⟩

end IsPrimitiveRoot
