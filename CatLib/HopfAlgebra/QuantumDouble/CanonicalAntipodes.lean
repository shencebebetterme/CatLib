/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:08:04 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteAntipode
public import Mathlib.LinearAlgebra.Contraction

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
  (TensorProduct.congr (WithConv.linearEquiv k _) (WithConv.linearEquiv k _)).trans
    (TensorProduct.dualDistribEquiv k H H)

@[simp] theorem dualPair_tmul (φ ψ : D) (x y : H) :
    dualPair k H (φ ⊗ₜ[k] ψ) (x ⊗ₜ[k] y) = φ.ofConv x * ψ.ofConv y := by
  simp [dualPair, mul_comm]

/-- The ordinary dual coproduct is transposed multiplication. -/
def dualComul : D →ₗ[k] D ⊗[k] D :=
  (dualPair k H).symm.toLinearMap ∘ₗ (LinearMap.mul' k H).dualMap ∘ₗ
    (WithConv.linearEquiv k _).toLinearMap

/-- The coopposite dual reverses the two output factors. -/
def dualCopComul : D →ₗ[k] D ⊗[k] D :=
  (TensorProduct.comm k D D).toLinearMap ∘ₗ dualComul k H

@[simp] theorem dualComul_apply (φ : D) (x y : H) :
    dualPair k H (dualComul k H φ) (x ⊗ₜ[k] y) = φ.ofConv (x * y) := by
  simp [dualComul]

@[simp] theorem dualCopComul_apply (φ : D) (x y : H) :
    dualPair k H (dualCopComul k H φ) (x ⊗ₜ[k] y) = φ.ofConv (y * x) := by
  rw [← dualComul_apply k H φ y x]
  change dualPair k H (TensorProduct.comm k D D (dualComul k H φ)) _ = _
  generalize dualComul k H φ = z
  induction z with
  | tmul a b => simp [mul_comm]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- The ordinary dual antipode is the transpose of `S_H`. -/
def dualAntipode : D ≃ₗ[k] D :=
  WithConv.congrLinearEquiv
    (LinearEquiv.ofBijective (antipode k (A := H)) (finite_antipode_bijective k H)).dualMap

/-- The antipode of the coopposite dual is the transpose of `S_H⁻¹`. -/
def dualCopAntipode : D ≃ₗ[k] D := (dualAntipode k H).symm

@[simp] theorem dualAntipode_apply (φ : D) (x : H) :
    (dualAntipode k H φ).ofConv x = φ.ofConv (antipode k x) := rfl

@[simp] theorem dualCopAntipode_apply_antipode (φ : D) (x : H) :
    (dualCopAntipode k H φ).ofConv (antipode k x) = φ.ofConv x := by
  rw [← dualAntipode_apply, dualCopAntipode, LinearEquiv.apply_symm_apply]

/-- The inverse antipode occurring on the second leg of EGNO (7.45). -/
theorem dualCopAntipode_symm : (dualCopAntipode k H).symm = dualAntipode k H := rfl

private theorem mul_map_apply (u v : D →ₗ[k] D) (s t : H → H)
    (hu : ∀ (φ : D) (x : H), (u φ).ofConv x = φ.ofConv (s x))
    (hv : ∀ (φ : D) (x : H), (v φ).ofConv x = φ.ofConv (t x))
    (z : D ⊗[k] D) (x : H) :
    (LinearMap.mul' k D (TensorProduct.map u v z)).ofConv x =
      ∑ i ∈ (ℛ k x).index, dualPair k H z (s ((ℛ k x).left i) ⊗ₜ[k] t ((ℛ k x).right i)) := by
  induction z with
  | tmul φ ψ =>
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, (ℛ k x).convMul_apply]
    simp only [dualPair_tmul, hu, hv]
  | add a b ha hb =>
    simp only [map_add, ofConv_add, LinearMap.add_apply, Finset.sum_add_distrib, ha, hb]

omit [FiniteDimensional k H] in
private theorem counit_value (φ : D) (x : H) :
    φ.ofConv (counit (R := k) x • (1 : H)) = (φ.ofConv 1 • (1 : D)).ofConv x := by
  rw [map_smul, ofConv_smul, LinearMap.smul_apply, LinearMap.convOne_apply,
    Algebra.algebraMap_self_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The two antipode equations for the ordinary dual coproduct. -/
theorem dualAntipode_laws (φ : D) :
    LinearMap.mul' k D ((dualAntipode k H).toLinearMap.rTensor D (dualComul k H φ)) =
        φ.ofConv 1 • (1 : D) ∧
    LinearMap.mul' k D ((dualAntipode k H).toLinearMap.lTensor D (dualComul k H φ)) =
        φ.ofConv 1 • (1 : D) := by
  constructor
  · apply WithConv.ext
    apply LinearMap.ext
    intro x
    refine (mul_map_apply k H _ LinearMap.id (antipode k) id
      (dualAntipode_apply k H) (fun _ _ => rfl) _ x).trans ?_
    simp only [dualComul_apply, id_eq, ← map_sum, sum_antipode_mul_eq_smul]
    exact counit_value k H φ x
  · apply WithConv.ext
    apply LinearMap.ext
    intro x
    refine (mul_map_apply k H LinearMap.id _ id (antipode k)
      (fun _ _ => rfl) (dualAntipode_apply k H) _ x).trans ?_
    simp only [dualComul_apply, id_eq, ← map_sum, sum_mul_antipode_eq_smul]
    exact counit_value k H φ x

/-- The two antipode equations for the reversed coproduct. -/
theorem dualCopAntipode_laws (φ : D) :
    LinearMap.mul' k D ((dualCopAntipode k H).toLinearMap.rTensor D (dualCopComul k H φ)) =
        φ.ofConv 1 • (1 : D) ∧
    LinearMap.mul' k D ((dualCopAntipode k H).toLinearMap.lTensor D (dualCopComul k H φ)) =
        φ.ofConv 1 • (1 : D) := by
  let S := LinearEquiv.ofBijective (antipode k (A := H)) (finite_antipode_bijective k H)
  have hs (x : H) : antipode k (S.symm x) = x := S.apply_symm_apply x
  have ht (ψ : D) (x : H) :
      ((dualCopAntipode k H).toLinearMap ψ).ofConv x = ψ.ofConv (S.symm x) := rfl
  constructor
  · apply WithConv.ext
    apply LinearMap.ext
    intro x
    refine (mul_map_apply k H _ LinearMap.id S.symm id ht (fun _ _ => rfl) _ x).trans ?_
    simp only [dualCopComul_apply, id_eq, ← map_sum]
    refine Eq.trans (congrArg φ.ofConv ?_) (counit_value k H φ x)
    apply (finite_antipode_bijective k H).1
    simp only [map_sum, antipode_mul_antidistrib, hs, map_smul, antipode_one]
    exact sum_mul_antipode_eq_smul (ℛ k x)
  · apply WithConv.ext
    apply LinearMap.ext
    intro x
    refine (mul_map_apply k H LinearMap.id _ id S.symm (fun _ _ => rfl) ht _ x).trans ?_
    simp only [dualCopComul_apply, id_eq, ← map_sum]
    refine Eq.trans (congrArg φ.ofConv ?_) (counit_value k H φ x)
    apply (finite_antipode_bijective k H).1
    simp only [map_sum, antipode_mul_antidistrib, hs, map_smul, antipode_one]
    exact sum_antipode_mul_eq_smul (ℛ k x)

end CatLib.QuantumDouble
