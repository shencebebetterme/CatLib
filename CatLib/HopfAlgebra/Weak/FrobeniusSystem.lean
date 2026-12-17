/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:09:35 +08:00
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Dual.Defs

/-! # Separable Frobenius systems for weak Hopf reconstruction

The order of the two families matters. We do not assume symmetry of
the Frobenius form, or invertibility of the dimension of a matrix block.
-/

@[expose] public section
namespace CatLib
open scoped TensorProduct
universe u v

/-- A Frobenius functional and a normalized dual tensor on R.
In a balanced product the splitting sends x ⊗ y to ∑ x pᵢ ⊗ qᵢ y. -/
structure FrobeniusSystem (k : Type u) (R : Type v) [Field k] [Ring R] [Algebra k R] where
  ι : Type v
  [finite : Fintype ι]
  φ : Module.Dual k R
  p : ι → R
  q : ι → R
  left (a : R) : ∑ i, φ (a * p i) • q i = a
  right (a : R) : ∑ i, φ (q i * a) • p i = a
  normalized : ∑ i, p i * q i = 1

attribute [instance] FrobeniusSystem.finite

namespace FrobeniusSystem
variable {k R : Type*} [Field k] [Ring R] [Algebra k R] (s : FrobeniusSystem k R)

/-- The dual tensor is central for the outer bimodule structure. -/
theorem central (a : R) :
    ∑ i, (a * s.p i) ⊗ₜ[k] s.q i = ∑ i, s.p i ⊗ₜ[k] (s.q i * a) := by
  calc
    _ = ∑ i, ∑ j, s.φ (s.q j * (a * s.p i)) • (s.p j ⊗ₜ[k] s.q i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, s.right]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [← mul_assoc, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum, s.left]

end FrobeniusSystem
end CatLib
