/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:34:37 +08:00
-/
module

public import CatLib.ConformalBlocks.Thickening
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.Algebra.Lie.TensorProduct

/-! # Canonical tensors in homogeneous sewing -/

@[expose] public section
namespace CatLib.ConformalBlocks

open TensorProduct Module
variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Contract the dual factor of a sewing tensor to get its endomorphism. -/
noncomputable def sewingContraction : V ⊗[K] Dual K V ≃ₗ[K] Module.End K V :=
  (TensorProduct.comm K _ _).trans (dualTensorHomEquivOfBasis (finBasis K V))

@[simp] theorem sewingContraction_tmul (v : V) (φ : Dual K V) (w : V) :
    sewingContraction K V (v ⊗ₜ[K] φ) w = φ w • v := rfl

/-- The canonical tensor on one homogeneous space, defined independently of the
basis as the preimage of the identity under contraction. -/
noncomputable def sewingTensor : V ⊗[K] Dual K V :=
  (sewingContraction K V).symm LinearMap.id

/-- In every basis the sewing tensor is the sum of paired basis and dual-basis elements. -/
theorem sewingTensor_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι K V) :
    sewingTensor K V = ∑ i, b i ⊗ₜ[K] b.coord i := by
  apply (sewingContraction K V).injective
  rw [sewingTensor, LinearEquiv.apply_symm_apply, map_sum]
  ext w
  simp [sewingContraction_tmul, Basis.coord_apply, LinearMap.sum_apply]

/-- The tensor balances the action of any linear map against its transpose on
the other branch. This gives the cancellation of the two diagonal current terms. -/
theorem sewingTensor_balance (D : Module.End K V) :
    D.rTensor (Dual K V) (sewingTensor K V) = D.dualMap.lTensor V (sewingTensor K V) := by
  let b := finBasis K V
  rw [sewingTensor_eq_sum K V b]
  apply (sewingContraction K V).injective
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  ext w
  simp only [LinearMap.sum_apply, sewingContraction_tmul, LinearMap.dualMap_apply,
    Basis.coord_apply]
  calc
    _ = D w := by simpa only [map_sum, map_smul] using congrArg D (b.sum_repr w)
    _ = _ := (b.sum_repr (D w)).symm

/-- The canonical tensor is fixed infinitesimally by the diagonal Lie algebra action. -/
theorem sewingTensor_lie_zero (L : Type*) [LieRing L] [LieAlgebra K L]
    [LieRingModule L V] [LieModule K L V] (x : L) : ⁅x, sewingTensor K V⁆ = 0 := by
  let D := LieModule.toEnd K L V x
  have hd : LieModule.toEnd K L (Dual K V) x = -D.dualMap := by ext φ w; rfl
  change D.rTensor (Dual K V) _ + (LieModule.toEnd K L (Dual K V) x).lTensor V _ = 0
  rw [hd, LinearMap.lTensor_neg, LinearMap.neg_apply, sewingTensor_balance]
  exact add_neg_cancel _

omit [FiniteDimensional K V] in
/-- Passing to the contragredient reverses a scalar infinitesimal charge. -/
theorem dual_scalar_charge (L : Type*) [LieRing L] [LieAlgebra K L]
    [LieRingModule L V] [LieModule K L V] (z : L) (c : K) (hz : ∀ v : V, ⁅z, v⁆ = c • v)
    (φ : Dual K V) : ⁅z, φ⁆ = (-c) • φ := by
  ext v
  simp [Module.Dual.lie_apply, hz]

/-- Assemble the canonical tensors of the graded pieces with the book's
weights `(-q)^d` using their chosen embeddings in the recipient module. -/
noncomputable def gradedSewingTensor (U : ℕ → Type*) [∀ d, AddCommGroup (U d)]
    [∀ d, Module K (U d)] [∀ d, FiniteDimensional K (U d)]
    {N : Type*} [AddCommGroup N] [Module K N] (j : ∀ d, U d ⊗[K] Dual K (U d) →ₗ[K] N)
    {R : Type*} [CommRing R] [Module R N] (q : R) (cutoff : ℕ) : N :=
  ∑ d ∈ Finset.range cutoff, (-q)^d • j d (sewingTensor K (U d))

/-- On the nth thickening, the actual canonical tensors give a cutoff-independent
sewing expression once all the degrees through n have been included. -/
theorem gradedSewingTensor_stabilizes (U : ℕ → Type*) [∀ d, AddCommGroup (U d)]
    [∀ d, Module K (U d)] [∀ d, FiniteDimensional K (U d)]
    {N : Type*} [AddCommGroup N] [Module K N] (j : ∀ d, U d ⊗[K] Dual K (U d) →ₗ[K] N)
    {R : Type*} [CommRing R] [Module R N] (q : R) {n b : ℕ} (hb : n+1 ≤ b) (hq : q^(n+1) = 0) :
    gradedSewingTensor K U j q b = gradedSewingTensor K U j q (n+1) :=
  sewingSum_truncate q (fun d ↦ j d (sewingTensor K (U d))) hb hq

end CatLib.ConformalBlocks
