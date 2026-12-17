/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:02:45 +08:00
-/
module

public import CatLib.LieTheory.HighestWeight.VermaModule
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.Tactic.Ring

/-! # Weight vectors under tensor products and Verma homomorphisms -/

@[expose] public section
namespace CatLib.LieTheory
open scoped TensorProduct
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- A tensor of weight vectors has the sum of their weights. -/
theorem tensor_weightVector {V W : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [AddCommGroup W] [Module K W]
    [LieRingModule L W] [LieModule K L W] {v : V} {w : W} {μ ν : L → K}
    (hv : ∀ x, ⁅x, v⁆ = μ x • v) (hw : ∀ x, ⁅x, w⁆ = ν x • w) (x : L) :
    ⁅x, v ⊗ₜ[K] w⁆ = (μ x + ν x) • (v ⊗ₜ[K] w) := by
  rw [TensorProduct.LieModule.lie_tmul_right, hv, hw, TensorProduct.tmul_smul, add_smul]
  rfl

/-- A nonzero singular vector induces a nonzero homomorphism from its Verma module. -/
theorem vermaLift_ne_zero (H N : LieSubalgebra K L) (μ : Module.Dual K H)
    {V : Type*} [AddCommGroup V] [Module (UniversalEnvelopingAlgebra K L) V] {v : V}
    (hv : v ≠ 0) (hN : ∀ x : N, UniversalEnvelopingAlgebra.ι K (x : L) • v = 0)
    (hH : ∀ h : H, UniversalEnvelopingAlgebra.ι K (h : L) • v =
      algebraMap K (UniversalEnvelopingAlgebra K L) (μ h) • v) :
    vermaLift H N μ v hN hH ≠ 0 := by
  intro he
  apply hv
  have h := LinearMap.congr_fun he
    (Submodule.Quotient.mk (1 : UniversalEnvelopingAlgebra K L))
  change (1 : UniversalEnvelopingAlgebra K L) • v = 0 at h
  simpa using h

/-- In rank one the scalar of the usual quadratic Casimir distinguishes the shifted
Weyl orbits of highest weights. The nonidentity element acts by μ ↦ −μ−2. -/
theorem slTwo_casimirScalar_eq_iff [CharZero K] (μ ν : K) :
    μ * (μ + 2) / 2 = ν * (ν + 2) / 2 ↔ μ = ν ∨ μ = -ν - 2 := by
  constructor
  · intro h
    have fac : (μ - ν) * (μ + ν + 2) = 0 := by linear_combination 2 * h
    rcases mul_eq_zero.mp fac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linear_combination h)
  · rintro (rfl | rfl) <;> ring

end CatLib.LieTheory
