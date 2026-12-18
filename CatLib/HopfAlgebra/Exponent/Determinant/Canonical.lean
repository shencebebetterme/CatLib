/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:12:02 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Determinant.Restriction
public import CatLib.HopfAlgebra.Exponent.Determinant.Hexagon

/-! # The determinant of the canonical element on an exterior tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent.Det
open Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000
open WithConv QuantumDouble
open scoped RingTheory.LinearMap
variable {k H V W : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k V] [FiniteDimensional k W]
    (π : H →ₐ[k] End k V) (σ : WithConv (Module.Dual k H) →ₐ[k] End k W)
local notation "D" => WithConv (Module.Dual k H)
local notation "T" => Units.val (canonical k H)
local notation "L" => Algebra.lmul k H
attribute [local instance] dualCopHopfAlgebra

theorem det_outer (t : H ⊗[k] D) :
    LinearMap.det (A := k) (M := (H ⊗[k] V) ⊗[k] W) (pair (pair (L) π) σ (outer t)) =
      LinearMap.det (pair (L) σ t) ^ finrank k V := by
  rw [outer, pair_map]
  apply repeated (L) σ _ (LinearEquiv.refl k (H ⊗[k] V))
  intro a x v
  simp

theorem det_inner (t : H ⊗[k] D) :
    LinearMap.det (A := k) (M := (H ⊗[k] V) ⊗[k] W) (pair (pair (L) π) σ (innerLeg t)) =
      LinearMap.det (pair π σ t) ^ finrank k H := by
  rw [innerLeg, pair_map]
  apply repeated π σ _ (TensorProduct.comm k V H)
  intro a x v
  simp

theorem det_first (t : H ⊗[k] D) :
    LinearMap.det (A := k) (M := (H ⊗[k] V) ⊗[k] W) (pair (pair (L) π) σ
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k D) t)) =
      LinearMap.det (pair (L) σ t) ^ finrank k V := by
  rw [pair_map]
  apply repeated (L) σ _ (shearEquiv π)
  exact fun a x v => shear_intertwines π a (x ⊗ₜ[k] v)

/-- Etingof–Gelaki Lemma 4.7(1), for any two finite-dimensional modules. -/
theorem canonical_det :
    LinearMap.det (pair π σ (T)) ^ finrank k H = 1 := by
  have nz : LinearMap.det (pair (L) σ (T)) ≠ 0 :=
    (((canonical k H).isUnit.map (pair (L) σ)).map LinearMap.det).ne_zero
  have h := det_first π σ (T)
  rw [hexagon, map_mul, map_mul, det_outer, det_inner] at h
  exact mul_left_cancel₀ (pow_ne_zero _ nz) (h.trans (mul_one _).symm)

end CatLib.HopfExponent.Det
