/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, R1537, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.DiagonalNichols.Derivation

/-! # Diagonal commutation with noncommutative polynomials -/

@[expose] public section
open FreeAlgebra
namespace CatLib.HopfCohomology.Pointed

/-- Move an element past any polynomial by scaling the generators. This is
used both in the linked algebra and in its realizations. -/
theorem mul_lift_of_diagonal {k ι A : Type*} [Field k] [Ring A] [Algebra k A]
    {g : A} {x : ι → A} {c : ι → k} (h : ∀ j, g * x j = c j • (x j * g))
    (u : FreeAlgebra k ι) :
    g * lift k x u = lift k x (scaleHom c u) * g := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes, Algebra.commutes]
  | grade1 j => simp [h j]
  | mul u v hu hv => rw [map_mul, ← mul_assoc, hu, mul_assoc, hv, map_mul, map_mul, mul_assoc]
  | add u v hu hv => simp only [map_add, mul_add, add_mul, hu, hv]

end CatLib.HopfCohomology.Pointed
