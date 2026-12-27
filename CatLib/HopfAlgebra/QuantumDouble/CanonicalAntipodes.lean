/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:08:04 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteAntipode
public import CatLib.HopfAlgebra.DualHopfAlgebra
public import CatLib.HopfAlgebra.Dual.Properties
public import CatLib.HopfAlgebra.Coopposite

/-!
# Antipodes on the dual and its coopposite

The two duals in EGNO 7.14.3 have the same algebra `WithConv (Dual k H)`.
We keep both coproducts explicit on this common carrier. The Hopf identities
below show which transpose is the antipode with each convention.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open Coalgebra HopfAlgebra WithConv Module
open scoped TensorProduct RingTheory.LinearMap

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)

/-- Pair a tensor of functionals with a tensor of vectors. -/
def dualPair : D ⊗[k] D ≃ₗ[k] Dual k (H ⊗[k] H) :=
  Hopf.Dual.dualDistribEquiv k H

@[simp] theorem dualPair_tmul (φ ψ : D) (x y : H) :
    dualPair k H (φ ⊗ₜ[k] ψ) (x ⊗ₜ[k] y) = φ.ofConv x * ψ.ofConv y :=
  Hopf.Dual.dualDistrib_tmul k H φ ψ x y

/-- The ordinary dual coproduct is transposed multiplication. -/
def dualComul : D →ₗ[k] D ⊗[k] D :=
  Hopf.Dual.comul k H

theorem dualComul_eq (φ : D) : dualComul k H φ = Hopf.Dual.comul k H φ := rfl

/-- The coopposite dual reverses the two output factors. -/
def dualCopComul : D →ₗ[k] D ⊗[k] D :=
  (TensorProduct.comm k D D).toLinearMap ∘ₗ dualComul k H

@[simp] theorem dualComul_apply (φ : D) (x y : H) :
    dualPair k H (dualComul k H φ) (x ⊗ₜ[k] y) = φ.ofConv (x * y) :=
  Hopf.Dual.dualDistrib_comul_tmul k H φ x y

@[simp] theorem dualCopComul_apply (φ : D) (x y : H) :
    dualPair k H (dualCopComul k H φ) (x ⊗ₜ[k] y) = φ.ofConv (y * x) := by
  exact (Hopf.Dual.dualDistrib_comm_tmul k H (dualComul k H φ) x y).trans
    (dualComul_apply k H φ y x)

/-- The ordinary dual antipode is the transpose of `S_H`. -/
def dualAntipode : D ≃ₗ[k] D :=
  LinearEquiv.ofBijective (Hopf.Dual.antipode k H) (finite_antipode_bijective k (Hopf.Dual k H))

/-- The antipode of the coopposite dual is the transpose of `S_H⁻¹`. -/
def dualCopAntipode : D ≃ₗ[k] D := (dualAntipode k H).symm

@[simp] theorem dualAntipode_apply (φ : D) (x : H) :
    (dualAntipode k H φ).ofConv x = φ.ofConv (antipode k x) := rfl

@[simp] theorem dualCopAntipode_apply_antipode (φ : D) (x : H) :
    (dualCopAntipode k H φ).ofConv (antipode k x) = φ.ofConv x := by
  rw [← dualAntipode_apply, dualCopAntipode, LinearEquiv.apply_symm_apply]

/-- The inverse antipode occurring on the second leg of EGNO (7.45). -/
theorem dualCopAntipode_symm : (dualCopAntipode k H).symm = dualAntipode k H := rfl

/-- The two antipode equations for the ordinary dual coproduct. -/
theorem dualAntipode_laws (φ : D) :
    LinearMap.mul' k D ((dualAntipode k H).toLinearMap.rTensor D (dualComul k H φ)) =
        φ.ofConv 1 • (1 : D) ∧
    LinearMap.mul' k D ((dualAntipode k H).toLinearMap.lTensor D (dualComul k H φ)) =
        φ.ofConv 1 • (1 : D) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact ⟨LinearMap.congr_fun (Hopf.Dual.mul_antipode_rTensor_comul k H) φ,
    LinearMap.congr_fun (Hopf.Dual.mul_antipode_lTensor_comul k H) φ⟩

/-- The two antipode equations for the reversed coproduct. -/
theorem dualCopAntipode_laws (φ : D) :
    LinearMap.mul' k D ((dualCopAntipode k H).toLinearMap.rTensor D (dualCopComul k H φ)) =
        φ.ofConv 1 • (1 : D) ∧
    LinearMap.mul' k D ((dualCopAntipode k H).toLinearMap.lTensor D (dualCopComul k H φ)) =
        φ.ofConv 1 • (1 : D) := by
  let := Coopposite.hopfAlgebra (finite_antipode_bijective k (Hopf.Dual k H))
  rw [← Algebra.algebraMap_eq_smul_one]
  exact ⟨mul_antipode_rTensor_comul_apply (R := k) (Coopposite.of (show Hopf.Dual k H from φ)),
    mul_antipode_lTensor_comul_apply (R := k) (Coopposite.of (show Hopf.Dual k H from φ))⟩

end CatLib.QuantumDouble
